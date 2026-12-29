module

public import Lean.Data.Json.FromToJson
public import Url.Error
public import Url.Percent
public import Url.IpAddr
public import Url.Punycode
public import Url.Host
public import Url.Origin
public import Url.Query

@[expose] public section

/-!
# WHATWG URL Standard Parser, Serializer & Ergonomic API

Implements the WHATWG URL Standard ({lit}`https://url.spec.whatwg.org/`):
- Total basic URL parser state machine (§4.3)
- URL serializer and path serializer (§4.5)
- Security origin computation including {lit}`blob:` URLs (§4.7)
- WHATWG URL getters and setters (§6.1)
- {lit}`docs.rs/url`-inspired ergonomic API ({lit}`Url.parse`, {lit}`Url.join`,
  {lit}`Url.makeRelative`, {lit}`Url.parseWithParams`, {lit}`Url.options`,
  validated immutable setters, and JSON serialization)
-/

namespace Url

/-- The path component of a WHATWG URL record (§4.1): either an opaque path
(for cannot-be-a-base URLs such as {lit}`mailto:user@example.com` or {lit}`data:text/plain,hi`)
or a list of hierarchical path segments. -/
inductive Path where
  /-- An opaque path string (cannot-be-a-base URL). -/
  | opaque (raw : String)
  /-- A list of hierarchical path segments (without leading {lit}`'/'`). -/
  | segments (segs : List String)
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

/-- Return whether a {name}`Host` is the empty host ({lit}`""`). -/
def Host.isEmptyHost : Host → Bool
  | .domain s => s.isEmpty
  | .opaque s => s.isEmpty
  | .ipv4 _ => false
  | .ipv6 _ => false

end Url

/-- A parsed WHATWG URL record (§4.1).

The top-level type lives at the root namespace so that {lit}`import Url` provides
{lit}`Url`, {lit}`Url.parse`, {lit}`Url.join`, {name}`Url.Host`, and {name}`Url.Origin`
without namespace stuttering. Default ports for special schemes are normalized to {lit}`none`. -/
@[ext] structure Url where
  /-- Lowercase ASCII URL scheme (without trailing {lit}`':'`), e.g. {lit}`"https"`. -/
  scheme : String
  /-- Percent-encoded username component (empty string if absent). -/
  username : String := ""
  /-- Percent-encoded password component (empty string if absent). -/
  password : String := ""
  /-- Optional host component (domain, opaque host, IPv4, or IPv6). -/
  host : Option Url.Host := none
  /-- Optional non-default port number (default ports for special schemes are stored as {lit}`none`). -/
  port : Option UInt16 := none
  /-- URL path: either opaque (cannot-be-a-base) or hierarchical segments. -/
  path : Url.Path := .segments []
  /-- Optional query string (without leading {lit}`'?'`). -/
  query : Option String := none
  /-- Optional fragment identifier (without leading {lit}`'#'`). -/
  fragment : Option String := none
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

namespace Url

/-!
## Internal WHATWG Helper Predicates
-/

/-- Return whether a string is a two-character Windows drive letter ({lit}`[A-Za-z][:|]`). -/
def isWindowsDriveLetter (s : String) : Bool :=
  match s.toList with
  | [c1, c2] => isAsciiAlpha c1 && (c2 == ':' || c2 == '|')
  | _ => false

/-- Return whether a string is a normalized Windows drive letter ({lit}`[A-Za-z]:`). -/
def isNormalizedWindowsDriveLetter (s : String) : Bool :=
  match s.toList with
  | [c1, ':'] => isAsciiAlpha c1
  | _ => false

/-- Normalize a Windows drive letter by replacing a trailing {lit}`'|'` with {lit}`':'`. -/
def normalizeWindowsDriveLetter (s : String) : String :=
  match s.toList with
  | [c1, '|'] => String.ofList [c1, ':']
  | _ => s

/-- Return whether the slice of {lit}`chars` starting at {lit}`idx` starts with a Windows drive letter
per WHATWG URL Standard §4.2. -/
def startsWithWindowsDriveLetter (chars : Array Char) (idx : Nat) : Bool :=
  match chars[idx]?, chars[idx + 1]? with
  | some c1, some c2 =>
    if isAsciiAlpha c1 && (c2 == ':' || c2 == '|') then
      match chars[idx + 2]? with
      | none => true
      | some c3 => c3 == '/' || c3 == '\\' || c3 == '?' || c3 == '#'
    else
      false
  | _, _ => false

/-- Return whether a path segment is a WHATWG §4.2 single-dot segment ({lit}`"."` or {lit}`"%2e"`). -/
def isSingleDotPathSegment (s : String) : Bool :=
  s == "." || toAsciiLower s == "%2e"

/-- Return whether a path segment is a WHATWG §4.2 double-dot segment
({lit}`".."`, {lit}`".%2e"`, {lit}`"%2e."`, or {lit}`"%2e%2e"`, case-insensitive). -/
def isDoubleDotPathSegment (s : String) : Bool :=
  let l := toAsciiLower s
  l == ".." || l == ".%2e" || l == "%2e." || l == "%2e%2e"

/-- Strip leading and trailing C0 controls and ASCII spaces ({lit}`U+0000`..{lit}`U+0020`). -/
def trimC0ControlAndSpace (cs : List Char) : List Char :=
  let trimmedFront := cs.dropWhile isC0ControlOrSpace
  (trimmedFront.reverse.dropWhile isC0ControlOrSpace).reverse

/-- Remove all ASCII tab ({lit}`'\t'`), LF ({lit}`'\n'`), and CR ({lit}`'\r'`) characters. -/
def removeAsciiTabAndNewline (cs : List Char) : List Char :=
  cs.filter (fun c => !isAsciiTabOrNewline c)

/-- Shorten a hierarchical URL path array per WHATWG URL Standard §4.2, preserving a
leading normalized Windows drive letter on {lit}`file` URLs. -/
def shortenPathArray (scheme : String) (segs : Array String) : Array String :=
  if scheme == "file" && segs.size == 1 then
    match segs[0]? with
    | some s => if isNormalizedWindowsDriveLetter s then segs else segs.pop
    | none => segs
  else
    segs.pop

/-- Parse a non-empty string of ASCII decimal digits into a natural number,
saturating at {lit}`65536` once exceeded while still validating all remaining
characters are ASCII digits (preventing {lit}`O(N^2)` bigint allocation on
adversarial port strings). -/
def parseDecimalDigits (s : String) : Option Nat :=
  let rec go (acc : Nat) : List Char → Option Nat
    | [] => some acc
    | c :: rest =>
      if isAsciiDigit c then
        let acc' := if acc > 65535 then 65536 else acc * 10 + (c.toNat - '0'.toNat)
        go acc' rest
      else
        none
  if s.isEmpty then none else go 0 s.toList

/-!
## URL Predicates & Getters
-/

/-- Return whether the URL has an opaque path (i.e. cannot be a base URL). -/
def cannotBeABase (u : Url) : Bool :=
  match u.path with
  | .opaque _ => true
  | .segments _ => false

/-- Return whether the URL has a host component (i.e. an authority section). -/
def hasAuthority (u : Url) : Bool :=
  u.host.isSome

/-- Return whether the URL includes a non-empty username or password (§4.2). -/
def includesCredentials (u : Url) : Bool :=
  !u.username.isEmpty || !u.password.isEmpty

/-- Return whether the URL cannot have a username, password, or port (§4.2):
its host is absent or empty, or its scheme is {lit}`"file"`. -/
def cannotHaveUsernamePasswordPort (u : Url) : Bool :=
  match u.host with
  | none => true
  | some h => h.isEmptyHost || u.scheme == "file"

/-- Serialize the URL's path component per WHATWG URL Standard §4.5. -/
def pathname (u : Url) : String :=
  match u.path with
  | .opaque raw => raw
  | .segments segs => segs.foldl (fun acc seg => acc ++ "/" ++ seg) ""

/-- Return the list of hierarchical path segments, or {lit}`none` if the URL has an opaque path. -/
def pathSegments (u : Url) : Option (List String) :=
  match u.path with
  | .opaque _ => none
  | .segments segs => some segs

/-- Serialize a {name}`Url` per WHATWG URL Standard §4.5.
When {lit}`excludeFragment` is {lit}`true`, the fragment component is omitted. -/
def format (u : Url) (excludeFragment : Bool := false) : String :=
  let out := u.scheme ++ ":"
  let out :=
    match u.host with
    | some h =>
      let out := out ++ "//"
      let out :=
        if u.includesCredentials then
          let out := out ++ u.username
          let out := if !u.password.isEmpty then out ++ ":" ++ u.password else out
          out ++ "@"
        else
          out
      let out := out ++ h.format
      match u.port with
      | some p => out ++ ":" ++ natToDecString p.toNat
      | none => out
    | none => out
  let out :=
    match u.host, u.path with
    | none, .segments ("" :: _ :: _) => out ++ "/."
    | _, _ => out
  let out := out ++ u.pathname
  let out :=
    match u.query with
    | some q => out ++ "?" ++ q
    | none => out
  if !excludeFragment then
    match u.fragment with
    | some f => out ++ "#" ++ f
    | none => out
  else
    out

instance : ToString Url := ⟨fun u => u.format⟩

instance : Ord Url where
  compare a b := compare a.format b.format

/-- Return the full serialized URL string (WHATWG {lit}`url.href`). -/
def href (u : Url) : String :=
  u.format

/-- Return the URL scheme followed by {lit}`':'` (WHATWG {lit}`url.protocol`). -/
def protocol (u : Url) : String :=
  u.scheme ++ ":"

/-- Return the formatted host string if present, or {lit}`none` otherwise. -/
def hostStr (u : Url) : Option String :=
  u.host.map Host.format

/-- Return the DNS domain name if the URL's host is a {name}`Host.domain`, or {lit}`none` otherwise. -/
def domain (u : Url) : Option String :=
  match u.host with
  | some (.domain name) => some name
  | _ => none

/-- Return the formatted hostname string, or {lit}`""` if the URL has no host (WHATWG {lit}`url.hostname`). -/
def hostname (u : Url) : String :=
  u.hostStr.getD ""

/-- Return the WHATWG {lit}`url.host` getter value: {lit}`""` if no host, {lit}`hostname` if no port,
or {lit}`hostname ++ ":" ++ port` when a port is present. -/
def hostAndPort (u : Url) : String :=
  match u.host with
  | none => ""
  | some h =>
    match u.port with
    | none => h.format
    | some p => h.format ++ ":" ++ natToDecString p.toNat

/-- Return the decimal port string, or {lit}`""` if no explicit port is stored (WHATWG {lit}`url.port`). -/
def portStr (u : Url) : String :=
  match u.port with
  | none => ""
  | some p => natToDecString p.toNat

/-- Return the explicit port if present, or the known default port for the URL's scheme. -/
def portOrKnownDefault (u : Url) : Option UInt16 :=
  match u.port with
  | some p => some p
  | none => defaultPortForScheme u.scheme

/-- Return the WHATWG {lit}`url.search` getter value: {lit}`""` if query is absent or empty,
otherwise {lit}`"?" ++ q`. -/
def search (u : Url) : String :=
  match u.query with
  | none => ""
  | some q => if q.isEmpty then "" else "?" ++ q

/-- Parse the URL's query component as {lit}`application/x-www-form-urlencoded` pairs. -/
def queryPairs (u : Url) : List (String × String) :=
  match u.query with
  | none => []
  | some q => Query.parse q

/-- Return the WHATWG {lit}`url.hash` getter value: {lit}`""` if fragment is absent or empty,
otherwise {lit}`"#" ++ f`. -/
def hash (u : Url) : String :=
  match u.fragment with
  | none => ""
  | some f => if f.isEmpty then "" else "#" ++ f

/-- Return the password as an {lit}`Option String` ({lit}`none` when empty). -/
def password? (u : Url) : Option String :=
  if u.password.isEmpty then none else some u.password

/-!
## WHATWG §4.3 Basic URL Parser State Machine
-/

/-- States of the WHATWG URL Standard §4.3 basic URL parser state machine. -/
inductive ParserState where
  /-- Scheme start state. -/
  | schemeStart
  /-- Scheme state. -/
  | scheme
  /-- No scheme state. -/
  | noScheme
  /-- Special relative or authority state. -/
  | specialRelativeOrAuthority
  /-- Path or authority state. -/
  | pathOrAuthority
  /-- Relative state. -/
  | relative
  /-- Relative slash state. -/
  | relativeSlash
  /-- Special authority slashes state. -/
  | specialAuthoritySlashes
  /-- Special authority ignore slashes state. -/
  | specialAuthorityIgnoreSlashes
  /-- Authority state. -/
  | authority
  /-- Host state. -/
  | host
  /-- Hostname state. -/
  | hostname
  /-- Port state. -/
  | port
  /-- File state. -/
  | file
  /-- File slash state. -/
  | fileSlash
  /-- File host state. -/
  | fileHost
  /-- Path start state. -/
  | pathStart
  /-- Path state. -/
  | path
  /-- Opaque path state. -/
  | opaquePath
  /-- Query state. -/
  | query
  /-- Fragment state. -/
  | fragment
  deriving Repr, DecidableEq, BEq

/-- Mutable representation of a URL path inside the basic URL parser. -/
inductive PathAcc where
  /-- Opaque path accumulated in reverse character order. -/
  | opaque (revChars : List Char)
  /-- Hierarchical path segments accumulated in an array. -/
  | segments (segs : Array String)

/-- Convert a {name}`Path` into a parser {name}`PathAcc`. -/
def PathAcc.ofPath : Path → PathAcc
  | .opaque raw => .opaque raw.toList.reverse
  | .segments segs => .segments segs.toArray

/-- Freeze a parser {name}`PathAcc` back into a {name}`Path`. -/
def PathAcc.toPath : PathAcc → Path
  | .opaque revChars => .opaque (String.ofList revChars.reverse)
  | .segments segs => .segments segs.toList

/-- Working URL state during basic URL parsing. -/
structure WorkingUrl where
  /-- Scheme string. -/
  scheme : String
  /-- Reversed username characters. -/
  usernameRev : List Char
  /-- Reversed password characters. -/
  passwordRev : List Char
  /-- Optional host. -/
  host : Option Host
  /-- Optional port. -/
  port : Option UInt16
  /-- Working path accumulator. -/
  path : PathAcc
  /-- Optional reversed query characters. -/
  queryRev : Option (List Char)
  /-- Optional reversed fragment characters. -/
  fragmentRev : Option (List Char)

/-- Convert a {name}`Url` into a {name}`WorkingUrl`. -/
def WorkingUrl.ofUrl (u : Url) : WorkingUrl :=
  { scheme := u.scheme
    usernameRev := u.username.toList.reverse
    passwordRev := u.password.toList.reverse
    host := u.host
    port := u.port
    path := PathAcc.ofPath u.path
    queryRev := u.query.map (fun s => s.toList.reverse)
    fragmentRev := u.fragment.map (fun s => s.toList.reverse) }

/-- Convert a {name}`WorkingUrl` back into a {name}`Url`. -/
def WorkingUrl.toUrl (w : WorkingUrl) : Url :=
  { scheme := w.scheme
    username := String.ofList w.usernameRev.reverse
    password := String.ofList w.passwordRev.reverse
    host := w.host
    port := w.port
    path := w.path.toPath
    query := w.queryRev.map (fun cs => String.ofList cs.reverse)
    fragment := w.fragmentRev.map (fun cs => String.ofList cs.reverse) }

/-- Return whether a {name}`WorkingUrl` has a non-empty username or password. -/
def WorkingUrl.includesCredentials (w : WorkingUrl) : Bool :=
  !w.usernameRev.isEmpty || !w.passwordRev.isEmpty

/-- Return whether a {name}`WorkingUrl` has an empty or absent host. -/
def WorkingUrl.hasEmptyHost (w : WorkingUrl) : Bool :=
  match w.host with
  | some h => h.isEmptyHost
  | none => true

/-- Append a segment to a {name}`WorkingUrl`'s hierarchical path. -/
def WorkingUrl.pushSegment (w : WorkingUrl) (seg : String) : WorkingUrl :=
  match w.path with
  | .segments segs => { w with path := .segments (segs.push seg) }
  | .opaque _ => w

/-- Shorten a {name}`WorkingUrl`'s hierarchical path per WHATWG §4.2. -/
def WorkingUrl.shortenPath (w : WorkingUrl) : WorkingUrl :=
  match w.path with
  | .segments segs => { w with path := .segments (shortenPathArray w.scheme segs) }
  | .opaque _ => w

/-- Outcome of running the WHATWG §4.3 basic URL parser, carrying both the latest
mutated {name}`Url` (needed by WHATWG in-place setters) and an optional {name}`ParseError`. -/
structure BasicParseOutcome where
  /-- The URL record after parsing (including any in-place updates made before failure). -/
  url : Url
  /-- Parse error, or {lit}`none` on success. -/
  error : Option ParseError

/-- Execute the WHATWG URL Standard §4.3 basic URL parser.

This function is completely total (structurally recursive on fuel) and faithfully implements
all 21 WHATWG parser states, preprocessing rules, Windows drive letter handling, state overrides,
and optional custom domain-to-ASCII processing ({lit}`domainToAscii?`).

Termination invariant: the parser state graph is a DAG except for at most two backward pointer
jumps across the entire parse — {lit}`.scheme` resetting to {lit}`ptr = 0` in {lit}`.noScheme`
and {lit}`.authority` rewinding by {lit}`bufRev.length` into {lit}`.host` — so total iterations
are strictly bounded by {lit}`≤ 3 * chars.size + 16` (well within {lit}`initFuel`). -/
def basicUrlParse (input : String) (base : Option Url := none)
    (existingUrl : Option Url := none)
    (stateOverride : Option ParserState := none)
    (domainToAscii? : Option (String → Except ParseError String) := none) : BasicParseOutcome :=
  let rawChars := input.toList
  let strippedChars :=
    match existingUrl with
    | none => trimC0ControlAndSpace rawChars
    | some _ => rawChars
  let chars := (removeAsciiTabAndNewline strippedChars).toArray
  let initUrl : WorkingUrl :=
    match existingUrl with
    | some u => WorkingUrl.ofUrl u
    | none =>
      { scheme := ""
        usernameRev := []
        passwordRev := []
        host := none
        port := none
        path := .segments #[]
        queryRev := none
        fragmentRev := none }
  let initState := stateOverride.getD .schemeStart
  let initFuel := (chars.size + 1) * 12 + 64
  let rec loop (fuel : Nat) (state : ParserState) (ptr : Nat) (bufRev : List Char)
      (atSignSeen : Bool) (insideBrackets : Bool) (passwordTokenSeen : Bool)
      (w : WorkingUrl) : BasicParseOutcome :=
    match fuel with
    | 0 => { url := w.toUrl, error := some .invalidAuthority }
    | fuel' + 1 =>
      let c? := chars[ptr]?
      match state with
      | .schemeStart =>
        match c? with
        | some c =>
          if isAsciiAlpha c then
            loop fuel' .scheme (ptr + 1) (toAsciiLowerChar c :: bufRev)
              atSignSeen insideBrackets passwordTokenSeen w
          else if stateOverride.isNone then
            loop fuel' .noScheme ptr bufRev
              atSignSeen insideBrackets passwordTokenSeen w
          else
            { url := w.toUrl, error := some .invalidScheme }
        | none =>
          if stateOverride.isNone then
            loop fuel' .noScheme ptr bufRev
              atSignSeen insideBrackets passwordTokenSeen w
          else
            { url := w.toUrl, error := some .invalidScheme }

      | .scheme =>
        match c? with
        | some c =>
          if isAsciiAlphanum c || c == '+' || c == '-' || c == '.' then
            loop fuel' .scheme (ptr + 1) (toAsciiLowerChar c :: bufRev)
              atSignSeen insideBrackets passwordTokenSeen w
          else if c == ':' then
            let bufStr := String.ofList bufRev.reverse
            if stateOverride.isSome then
              let curSpecial := isSpecialScheme w.scheme
              let newSpecial := isSpecialScheme bufStr
              if curSpecial && !newSpecial then
                { url := w.toUrl, error := some .setSchemeFailed }
              else if !curSpecial && newSpecial then
                { url := w.toUrl, error := some .setSchemeFailed }
              else if (w.includesCredentials || w.port.isSome) && bufStr == "file" then
                { url := w.toUrl, error := some .setSchemeFailed }
              else if w.scheme == "file" && w.hasEmptyHost then
                { url := w.toUrl, error := some .setSchemeFailed }
              else
                let w1 := { w with scheme := bufStr }
                let w2 :=
                  if w1.port == defaultPortForScheme w1.scheme then
                    { w1 with port := none }
                  else
                    w1
                { url := w2.toUrl, error := none }
            else
              let w1 := { w with scheme := bufStr }
              if w1.scheme == "file" then
                loop fuel' .file (ptr + 1) []
                  atSignSeen insideBrackets passwordTokenSeen w1
              else if isSpecialScheme w1.scheme then
                match base with
                | some b =>
                  if b.scheme == w1.scheme then
                    loop fuel' .specialRelativeOrAuthority (ptr + 1) []
                      atSignSeen insideBrackets passwordTokenSeen w1
                  else
                    loop fuel' .specialAuthoritySlashes (ptr + 1) []
                      atSignSeen insideBrackets passwordTokenSeen w1
                | none =>
                  loop fuel' .specialAuthoritySlashes (ptr + 1) []
                    atSignSeen insideBrackets passwordTokenSeen w1
              else if chars[ptr + 1]? == some '/' then
                loop fuel' .pathOrAuthority (ptr + 2) []
                  atSignSeen insideBrackets passwordTokenSeen w1
              else
                let w2 := { w1 with path := .opaque [] }
                loop fuel' .opaquePath (ptr + 1) []
                  atSignSeen insideBrackets passwordTokenSeen w2
          else if stateOverride.isNone then
            loop fuel' .noScheme 0 []
              atSignSeen insideBrackets passwordTokenSeen w
          else
            { url := w.toUrl, error := some .invalidScheme }
        | none =>
          if stateOverride.isNone then
            loop fuel' .noScheme 0 []
              atSignSeen insideBrackets passwordTokenSeen w
          else
            { url := w.toUrl, error := some .invalidScheme }

      | .noScheme =>
        match base with
        | none =>
          { url := w.toUrl, error := some .relativeUrlWithoutBase }
        | some b =>
          if b.cannotBeABase && c? != some '#' then
            { url := w.toUrl, error := some .relativeUrlWithCannotBeABaseBase }
          else if b.cannotBeABase && c? == some '#' then
            let w1 : WorkingUrl :=
              { w with
                scheme := b.scheme
                path := PathAcc.ofPath b.path
                queryRev := b.query.map (fun s => s.toList.reverse)
                fragmentRev := some [] }
            loop fuel' .fragment (ptr + 1) bufRev
              atSignSeen insideBrackets passwordTokenSeen w1
          else if b.scheme != "file" then
            loop fuel' .relative ptr bufRev
              atSignSeen insideBrackets passwordTokenSeen w
          else
            loop fuel' .file ptr bufRev
              atSignSeen insideBrackets passwordTokenSeen w

      | .specialRelativeOrAuthority =>
        if c? == some '/' && chars[ptr + 1]? == some '/' then
          loop fuel' .specialAuthorityIgnoreSlashes (ptr + 2) bufRev
            atSignSeen insideBrackets passwordTokenSeen w
        else
          loop fuel' .relative ptr bufRev
            atSignSeen insideBrackets passwordTokenSeen w

      | .pathOrAuthority =>
        if c? == some '/' then
          loop fuel' .authority (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen w
        else
          loop fuel' .path ptr bufRev
            atSignSeen insideBrackets passwordTokenSeen w

      | .relative =>
        match base with
        | none => { url := w.toUrl, error := some .relativeUrlWithoutBase }
        | some b =>
          let w1 := { w with scheme := b.scheme }
          if c? == some '/' then
            loop fuel' .relativeSlash (ptr + 1) bufRev
              atSignSeen insideBrackets passwordTokenSeen w1
          else if isSpecialScheme w1.scheme && c? == some '\\' then
            loop fuel' .relativeSlash (ptr + 1) bufRev
              atSignSeen insideBrackets passwordTokenSeen w1
          else
            let w2 : WorkingUrl :=
              { w1 with
                usernameRev := b.username.toList.reverse
                passwordRev := b.password.toList.reverse
                host := b.host
                port := b.port
                path := PathAcc.ofPath b.path
                queryRev := b.query.map (fun s => s.toList.reverse) }
            match c? with
            | some '?' =>
              loop fuel' .query (ptr + 1) bufRev
                atSignSeen insideBrackets passwordTokenSeen { w2 with queryRev := some [] }
            | some '#' =>
              loop fuel' .fragment (ptr + 1) bufRev
                atSignSeen insideBrackets passwordTokenSeen { w2 with fragmentRev := some [] }
            | some _ =>
              let w3 := ({ w2 with queryRev := none }).shortenPath
              loop fuel' .path ptr bufRev
                atSignSeen insideBrackets passwordTokenSeen w3
            | none =>
              { url := w2.toUrl, error := none }

      | .relativeSlash =>
        if isSpecialScheme w.scheme && (c? == some '/' || c? == some '\\') then
          loop fuel' .specialAuthorityIgnoreSlashes (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen w
        else if c? == some '/' then
          loop fuel' .authority (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen w
        else
          match base with
          | none => { url := w.toUrl, error := some .relativeUrlWithoutBase }
          | some b =>
            let w1 : WorkingUrl :=
              { w with
                usernameRev := b.username.toList.reverse
                passwordRev := b.password.toList.reverse
                host := b.host
                port := b.port }
            loop fuel' .path ptr bufRev
              atSignSeen insideBrackets passwordTokenSeen w1

      | .specialAuthoritySlashes =>
        if c? == some '/' && chars[ptr + 1]? == some '/' then
          loop fuel' .specialAuthorityIgnoreSlashes (ptr + 2) bufRev
            atSignSeen insideBrackets passwordTokenSeen w
        else
          loop fuel' .specialAuthorityIgnoreSlashes ptr bufRev
            atSignSeen insideBrackets passwordTokenSeen w

      | .specialAuthorityIgnoreSlashes =>
        if c? != some '/' && c? != some '\\' then
          loop fuel' .authority ptr bufRev
            atSignSeen insideBrackets passwordTokenSeen w
        else
          loop fuel' .specialAuthorityIgnoreSlashes (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen w

      | .authority =>
        if c? == some '@' then
          let bufChars := bufRev.reverse
          let fullChars := if atSignSeen then '%' :: '4' :: '0' :: bufChars else bufChars
          let (uRev, pRev, pwSeen') :=
            fullChars.foldl (fun (uAcc, pAcc, pwSeen) cp =>
              if cp == ':' && !pwSeen then
                (uAcc, pAcc, true)
              else if pwSeen then
                (uAcc, pushPercentEncodedChar .userinfo cp pAcc, pwSeen)
              else
                (pushPercentEncodedChar .userinfo cp uAcc, pAcc, pwSeen))
              (w.usernameRev, w.passwordRev, passwordTokenSeen)
          let w1 := { w with usernameRev := uRev, passwordRev := pRev }
          loop fuel' .authority (ptr + 1) []
            true insideBrackets pwSeen' w1
        else if c? == none || c? == some '/' || c? == some '?' || c? == some '#' ||
                (isSpecialScheme w.scheme && c? == some '\\') then
          if atSignSeen && bufRev.isEmpty then
            { url := w.toUrl, error := some .hostMissing }
          else
            let rewindPtr := ptr - bufRev.length
            loop fuel' .host rewindPtr []
              atSignSeen insideBrackets passwordTokenSeen w
        else
          match c? with
          | some c =>
            loop fuel' .authority (ptr + 1) (c :: bufRev)
              atSignSeen insideBrackets passwordTokenSeen w
          | none =>
            { url := w.toUrl, error := none }

      | .host | .hostname =>
        if stateOverride.isSome && w.scheme == "file" then
          loop fuel' .fileHost ptr bufRev
            atSignSeen insideBrackets passwordTokenSeen w
        else if c? == some ':' && !insideBrackets then
          if bufRev.isEmpty then
            { url := w.toUrl, error := some .emptyHost }
          else if stateOverride == some .hostname then
            { url := w.toUrl, error := some .invalidDomainCharacter }
          else
            let bufStr := String.ofList bufRev.reverse
            match Host.parseWhatwg bufStr (!isSpecialScheme w.scheme) domainToAscii? with
            | .error e => { url := w.toUrl, error := some e }
            | .ok h =>
              let w1 := { w with host := some h }
              loop fuel' .port (ptr + 1) []
                atSignSeen insideBrackets passwordTokenSeen w1
        else if c? == none || c? == some '/' || c? == some '?' || c? == some '#' ||
                (isSpecialScheme w.scheme && c? == some '\\') then
          if isSpecialScheme w.scheme && bufRev.isEmpty then
            { url := w.toUrl, error := some .emptyHost }
          else if stateOverride.isSome && bufRev.isEmpty &&
                  (w.includesCredentials || w.port.isSome) then
            { url := w.toUrl, error := some .emptyHost }
          else
            let bufStr := String.ofList bufRev.reverse
            match Host.parseWhatwg bufStr (!isSpecialScheme w.scheme) domainToAscii? with
            | .error e => { url := w.toUrl, error := some e }
            | .ok h =>
              let w1 := { w with host := some h }
              if stateOverride.isSome then
                { url := w1.toUrl, error := none }
              else
                loop fuel' .pathStart ptr []
                  atSignSeen insideBrackets passwordTokenSeen w1
        else
          match c? with
          | some c =>
            let ib' := if c == '[' then true else if c == ']' then false else insideBrackets
            loop fuel' state (ptr + 1) (c :: bufRev)
              atSignSeen ib' passwordTokenSeen w
          | none =>
            { url := w.toUrl, error := none }

      | .port =>
        match c? with
        | some c =>
          if isAsciiDigit c then
            loop fuel' .port (ptr + 1) (c :: bufRev)
              atSignSeen insideBrackets passwordTokenSeen w
          else if c == '/' || c == '?' || c == '#' ||
                  (isSpecialScheme w.scheme && c == '\\') || stateOverride.isSome then
            if !bufRev.isEmpty then
              let bufStr := String.ofList bufRev.reverse
              match parseDecimalDigits bufStr with
              | none => { url := w.toUrl, error := some .invalidPort }
              | some portNum =>
                if portNum > 65535 then
                  { url := w.toUrl, error := some .invalidPort }
                else
                  let p := UInt16.ofNat portNum
                  let newPort := if defaultPortForScheme w.scheme == some p then none else some p
                  let w1 := { w with port := newPort }
                  if stateOverride.isSome then
                    { url := w1.toUrl, error := none }
                  else
                    loop fuel' .pathStart ptr []
                      atSignSeen insideBrackets passwordTokenSeen w1
            else if stateOverride.isSome then
              { url := w.toUrl, error := none }
            else
              loop fuel' .pathStart ptr []
                atSignSeen insideBrackets passwordTokenSeen w
          else
            { url := w.toUrl, error := some .invalidPort }
        | none =>
          if !bufRev.isEmpty then
            let bufStr := String.ofList bufRev.reverse
            match parseDecimalDigits bufStr with
            | none => { url := w.toUrl, error := some .invalidPort }
            | some portNum =>
              if portNum > 65535 then
                { url := w.toUrl, error := some .invalidPort }
              else
                let p := UInt16.ofNat portNum
                let newPort := if defaultPortForScheme w.scheme == some p then none else some p
                let w1 := { w with port := newPort }
                if stateOverride.isSome then
                  { url := w1.toUrl, error := none }
                else
                  loop fuel' .pathStart ptr []
                    atSignSeen insideBrackets passwordTokenSeen w1
          else if stateOverride.isSome then
            { url := w.toUrl, error := none }
          else
            loop fuel' .pathStart ptr []
              atSignSeen insideBrackets passwordTokenSeen w

      | .file =>
        let w1 := { w with scheme := "file", host := some (.domain "") }
        if c? == some '/' || c? == some '\\' then
          loop fuel' .fileSlash (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen w1
        else
          match base with
          | some b =>
            if b.scheme == "file" then
              let w2 : WorkingUrl :=
                { w1 with
                  host := b.host
                  path := PathAcc.ofPath b.path
                  queryRev := b.query.map (fun s => s.toList.reverse) }
              match c? with
              | some '?' =>
                loop fuel' .query (ptr + 1) bufRev
                  atSignSeen insideBrackets passwordTokenSeen { w2 with queryRev := some [] }
              | some '#' =>
                loop fuel' .fragment (ptr + 1) bufRev
                  atSignSeen insideBrackets passwordTokenSeen { w2 with fragmentRev := some [] }
              | some _ =>
                let w3 := { w2 with queryRev := none }
                let w4 :=
                  if !startsWithWindowsDriveLetter chars ptr then
                    w3.shortenPath
                  else
                    { w3 with path := .segments #[] }
                loop fuel' .path ptr bufRev
                  atSignSeen insideBrackets passwordTokenSeen w4
              | none =>
                { url := w2.toUrl, error := none }
            else
              loop fuel' .path ptr bufRev
                atSignSeen insideBrackets passwordTokenSeen w1
          | none =>
            loop fuel' .path ptr bufRev
              atSignSeen insideBrackets passwordTokenSeen w1

      | .fileSlash =>
        if c? == some '/' || c? == some '\\' then
          loop fuel' .fileHost (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen w
        else
          let w1 :=
            match base with
            | some b =>
              if b.scheme == "file" then
                let wHost := { w with host := b.host }
                if !startsWithWindowsDriveLetter chars ptr then
                  match b.path with
                  | .segments (first :: _) =>
                    if isNormalizedWindowsDriveLetter first then
                      wHost.pushSegment first
                    else
                      wHost
                  | _ => wHost
                else
                  wHost
              else
                w
            | none => w
          loop fuel' .path ptr bufRev
            atSignSeen insideBrackets passwordTokenSeen w1

      | .fileHost =>
        if c? == none || c? == some '/' || c? == some '\\' ||
           c? == some '?' || c? == some '#' then
          let bufStr := String.ofList bufRev.reverse
          if stateOverride.isNone && isWindowsDriveLetter bufStr then
            loop fuel' .path ptr bufRev
              atSignSeen insideBrackets passwordTokenSeen w
          else if bufRev.isEmpty then
            let w1 := { w with host := some (.domain "") }
            if stateOverride.isSome then
              { url := w1.toUrl, error := none }
            else
              loop fuel' .pathStart ptr []
                atSignSeen insideBrackets passwordTokenSeen w1
          else
            match Host.parseWhatwg bufStr false domainToAscii? with
            | .error e => { url := w.toUrl, error := some e }
            | .ok h =>
              let h' := if h == .domain "localhost" then .domain "" else h
              let w1 := { w with host := some h' }
              if stateOverride.isSome then
                { url := w1.toUrl, error := none }
              else
                loop fuel' .pathStart ptr []
                  atSignSeen insideBrackets passwordTokenSeen w1
        else
          match c? with
          | some c =>
            loop fuel' .fileHost (ptr + 1) (c :: bufRev)
              atSignSeen insideBrackets passwordTokenSeen w
          | none =>
            { url := w.toUrl, error := none }

      | .pathStart =>
        if isSpecialScheme w.scheme then
          if c? != some '/' && c? != some '\\' then
            loop fuel' .path ptr bufRev
              atSignSeen insideBrackets passwordTokenSeen w
          else
            loop fuel' .path (ptr + 1) bufRev
              atSignSeen insideBrackets passwordTokenSeen w
        else if stateOverride.isNone && c? == some '?' then
          loop fuel' .query (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen { w with queryRev := some [] }
        else if stateOverride.isNone && c? == some '#' then
          loop fuel' .fragment (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen { w with fragmentRev := some [] }
        else if c?.isSome then
          if c? != some '/' then
            loop fuel' .path ptr bufRev
              atSignSeen insideBrackets passwordTokenSeen w
          else
            loop fuel' .path (ptr + 1) bufRev
              atSignSeen insideBrackets passwordTokenSeen w
        else if stateOverride.isSome && w.host.isNone then
          { url := (w.pushSegment "").toUrl, error := none }
        else
          { url := w.toUrl, error := none }

      | .path =>
        let isSlash := c? == some '/' || (isSpecialScheme w.scheme && c? == some '\\')
        let isEndOfSeg :=
          c? == none || isSlash ||
          (stateOverride.isNone && (c? == some '?' || c? == some '#'))
        if isEndOfSeg then
          let bufStr := String.ofList bufRev.reverse
          let w1 :=
            if isDoubleDotPathSegment bufStr then
              let ws := w.shortenPath
              if !isSlash then ws.pushSegment "" else ws
            else if isSingleDotPathSegment bufStr && !isSlash then
              w.pushSegment ""
            else if !isSingleDotPathSegment bufStr then
              let seg :=
                if w.scheme == "file" && isWindowsDriveLetter bufStr then
                  match w.path with
                  | .segments segs =>
                    if segs.isEmpty then normalizeWindowsDriveLetter bufStr else bufStr
                  | .opaque _ => bufStr
                else
                  bufStr
              w.pushSegment seg
            else
              w
          match c? with
          | none =>
            { url := w1.toUrl, error := none }
          | some '?' =>
            loop fuel' .query (ptr + 1) []
              atSignSeen insideBrackets passwordTokenSeen { w1 with queryRev := some [] }
          | some '#' =>
            loop fuel' .fragment (ptr + 1) []
              atSignSeen insideBrackets passwordTokenSeen { w1 with fragmentRev := some [] }
          | some _ =>
            loop fuel' .path (ptr + 1) []
              atSignSeen insideBrackets passwordTokenSeen w1
        else
          match c? with
          | some c =>
            loop fuel' .path (ptr + 1) (pushPercentEncodedChar .path c bufRev)
              atSignSeen insideBrackets passwordTokenSeen w
          | none =>
            { url := w.toUrl, error := none }

      | .opaquePath =>
        match c? with
        | some '?' =>
          loop fuel' .query (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen { w with queryRev := some [] }
        | some '#' =>
          loop fuel' .fragment (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen { w with fragmentRev := some [] }
        | some ' ' =>
          let w1 :=
            match w.path with
            | .opaque revChars =>
              let revChars' :=
                if chars[ptr + 1]? == some '?' || chars[ptr + 1]? == some '#' then
                  '0' :: '2' :: '%' :: revChars
                else
                  ' ' :: revChars
              { w with path := .opaque revChars' }
            | .segments _ => w
          loop fuel' .opaquePath (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen w1
        | some c =>
          let w1 :=
            match w.path with
            | .opaque revChars =>
              { w with path := .opaque (pushPercentEncodedChar .c0Control c revChars) }
            | .segments _ => w
          loop fuel' .opaquePath (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen w1
        | none =>
          { url := w.toUrl, error := none }

      | .query =>
        if stateOverride.isNone && c? == some '#' then
          loop fuel' .fragment (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen { w with fragmentRev := some [] }
        else
          match c? with
          | some c =>
            let es := if isSpecialScheme w.scheme then EncodeSet.specialQuery else EncodeSet.query
            let qRev := pushPercentEncodedChar es c (w.queryRev.getD [])
            loop fuel' .query (ptr + 1) bufRev
              atSignSeen insideBrackets passwordTokenSeen { w with queryRev := some qRev }
          | none =>
            { url := w.toUrl, error := none }

      | .fragment =>
        match c? with
        | some c =>
          let fRev := pushPercentEncodedChar .fragment c (w.fragmentRev.getD [])
          loop fuel' .fragment (ptr + 1) bufRev
            atSignSeen insideBrackets passwordTokenSeen { w with fragmentRev := some fRev }
        | none =>
          { url := w.toUrl, error := none }

  loop initFuel initState 0 [] false false false initUrl

/-!
## Public Parsing & Resolution API
-/

/-- Parse an absolute URL string per WHATWG URL Standard §4.3. -/
def parse (input : String)
    (domainToAscii? : Option (String → Except ParseError String) := none) :
    Except ParseError Url :=
  let res := basicUrlParse input none none none domainToAscii?
  match res.error with
  | some e => .error e
  | none => .ok res.url

/-- Parse a URL string relative to a base {name}`Url` per WHATWG URL Standard §4.3. -/
def parseWithBase (base : Url) (input : String)
    (domainToAscii? : Option (String → Except ParseError String) := none) :
    Except ParseError Url :=
  let res := basicUrlParse input (some base) none none domainToAscii?
  match res.error with
  | some e => .error e
  | none => .ok res.url

/-- Parse a URL string relative to a base URL string. -/
def parseWithBaseStr (baseStr input : String)
    (domainToAscii? : Option (String → Except ParseError String) := none) :
    Except ParseError Url := do
  let base ← parse baseStr domainToAscii?
  parseWithBase base input domainToAscii?

/-- Resolve a URL reference string against a base {name}`Url` (alias for {name}`parseWithBase`). -/
def join (base : Url) (input : String) : Except ParseError Url :=
  parseWithBase base input

/-- Parse an absolute URL string and append {lit}`application/x-www-form-urlencoded` query
parameters (inspired by {lit}`docs.rs/url::Url::parse_with_params`). -/
def parseWithParams (input : String) (params : List (String × String)) : Except ParseError Url := do
  let u ← parse input
  if params.isEmpty then
    .ok u
  else
    let allPairs := u.queryPairs ++ params
    .ok { u with query := some (Query.serialize allPairs) }

/-- Builder options for configuring URL parsing (inspired by {lit}`docs.rs/url::ParseOptions`). -/
structure ParseOptions where
  /-- Optional base URL for resolving relative references. -/
  baseUrl : Option Url := none
  /-- Optional custom domain-to-ASCII processor (e.g. full UTS #46 IDNA via {lit}`lean-idna`). -/
  domainToAscii? : Option (String → Except ParseError String) := none
  deriving Inhabited

/-- Create default {name}`ParseOptions` with no base URL and built-in basic domain processing. -/
def options : ParseOptions := {}

/-- Configure the base URL on {name}`ParseOptions`. -/
def ParseOptions.withBaseUrl (opts : ParseOptions) (base : Url) : ParseOptions :=
  { opts with baseUrl := some base }

/-- Configure a custom domain-to-ASCII processor on {name}`ParseOptions`. -/
def ParseOptions.withDomainToAscii (opts : ParseOptions)
    (fn : String → Except ParseError String) : ParseOptions :=
  { opts with domainToAscii? := some fn }

/-- Parse a URL string using the configured {name}`ParseOptions`. -/
def ParseOptions.parse (opts : ParseOptions) (input : String) : Except ParseError Url :=
  match opts.baseUrl with
  | some base => Url.parseWithBase base input opts.domainToAscii?
  | none => Url.parse input opts.domainToAscii?

/-!
## Security Origin (WHATWG §4.7)
-/

/-- Compute the tuple origin of a non-{lit}`blob` URL if its scheme has a tuple origin. -/
def tupleOriginDirect (u : Url) : Origin :=
  match u.scheme with
  | "ftp" | "http" | "https" | "ws" | "wss" =>
    match u.host, u.portOrKnownDefault with
    | some h, some p => .tuple u.scheme h p
    | _, _ => .opaque
  | _ => .opaque

/-- Compute the security {name}`Origin` of a {name}`Url` per WHATWG URL Standard §4.7.

- {lit}`http`, {lit}`https`, {lit}`ws`, {lit}`wss`, and {lit}`ftp` return a tuple origin.
- {lit}`blob:` parses its path as a URL and returns that URL's tuple origin if its scheme is
  {lit}`http` or {lit}`https`, or {name}`Origin.opaque` otherwise.
- {lit}`file:` and all other schemes return {name}`Origin.opaque`. -/
def origin (u : Url) : Origin :=
  if u.scheme == "blob" then
    match parse u.pathname with
    | .ok inner =>
      if inner.scheme == "http" || inner.scheme == "https" then
        tupleOriginDirect inner
      else
        .opaque
    | .error _ => .opaque
  else
    tupleOriginDirect u

/-!
## Relative Path Construction ({lit}`makeRelative`)
-/

/-- Tail-recursive worker for {lit}`commonPrefixLen`. -/
def commonPrefixLenGo (acc : Nat) : List String → List String → Nat
  | a :: as, b :: bs => if a == b then commonPrefixLenGo (acc + 1) as bs else acc
  | _, _ => acc

/-- Count the length of the longest common prefix of two string lists. -/
def commonPrefixLen (xs ys : List String) : Nat :=
  commonPrefixLenGo 0 xs ys

/-- Compute a relative URL reference from {lit}`base` to {lit}`target` when both share the same
scheme, credentials, host, and port and neither has an opaque path (inspired by
{lit}`docs.rs/url::Url::make_relative`). Returns {lit}`none` when no round-trip-safe relative
reference exists (for example, leaving a {lit}`file:` Windows drive letter for a non-drive path). -/
def makeRelative (base target : Url) : Option String :=
  if base.scheme != target.scheme ||
     base.host != target.host ||
     base.port != target.port ||
     base.username != target.username ||
     base.password != target.password then
    none
  else
    match base.path, target.path with
    | .segments baseSegs, .segments targetSegs =>
      if targetSegs.isEmpty && !baseSegs.isEmpty then
        none
      else
        let fragSuffix :=
          match target.fragment with
          | some f => "#" ++ f
          | none => ""
        let queryAndFrag :=
          match target.query with
          | some q => "?" ++ q ++ fragSuffix
          | none => fragSuffix
        let isFile := base.scheme == "file"
        let baseDrive? : Option String :=
          if isFile then
            match baseSegs with
            | d :: _ => if isNormalizedWindowsDriveLetter d then some d else none
            | [] => none
          else none
        let targetDrive? : Option String :=
          if isFile then
            match targetSegs with
            | d :: _ => if isNormalizedWindowsDriveLetter d then some d else none
            | [] => none
          else none
        let needsDotSlash (seg : String) : Bool :=
          seg.toList.contains ':' || isSingleDotPathSegment seg ||
          isDoubleDotPathSegment seg || (isFile && isWindowsDriveLetter seg)
        if baseSegs == targetSegs then
          if base.query == target.query then
            some fragSuffix
          else if target.query.isSome then
            some queryAndFrag
          else
            match baseDrive?, targetSegs with
            | some d, [_] =>
              -- Cannot clear query with "./C:" (joins to "/C:/C:"); root-relative "/C:" round-trips.
              some ("/" ++ d ++ fragSuffix)
            | _, _ =>
              match targetSegs.reverse with
              | [] => none
              | "" :: _ => some ("./" ++ fragSuffix)
              | last :: _ =>
                if needsDotSlash last then
                  some ("./" ++ last ++ fragSuffix)
                else
                  some (last ++ fragSuffix)
        else
          match baseDrive?, targetDrive? with
          | some _, none =>
            -- On `file:` URLs whose base has a Windows drive letter, neither relative nor
            -- single-slash paths can discard the drive letter without repeating authority.
            none
          | some bd, some td =>
            if bd != td || targetSegs == [td] then
              -- Target starts with a normalized Windows drive letter, so `target.pathname`
              -- starts with `"/X:"` (never `"//"`), and `fileSlash` skips copying `bd`.
              some (target.pathname ++ queryAndFrag)
            else
              -- Same drive letter and `targetSegs.length >= 2`.
              -- When `baseSegs == [bd]`, `shortenPath` preserves `[bd]`.
              let baseDir :=
                match baseSegs with
                | [_] => baseSegs
                | _ => baseSegs.dropLast
              let targetDir := targetSegs.dropLast
              let common := commonPrefixLen baseDir targetDir
              let ups := baseDir.length - common
              let rem := targetSegs.drop common
              let pathPart :=
                if ups == 0 then
                  match rem with
                  | [] => ""
                  | [""] => "./"
                  | "" :: _ => "./" ++ joinStrings "/" rem
                  | first :: _ =>
                    if needsDotSlash first then
                      "./" ++ joinStrings "/" rem
                    else
                      joinStrings "/" rem
                else
                  let upSegs := List.replicate ups ".."
                  joinStrings "/" (upSegs ++ rem)
              some (pathPart ++ queryAndFrag)
          | none, _ =>
            let baseDir := baseSegs.dropLast
            let targetDir := targetSegs.dropLast
            let common := commonPrefixLen baseDir targetDir
            let ups := baseDir.length - common
            let rem := targetSegs.drop common
            let pathPart :=
              if ups == 0 then
                match rem with
                | [] => ""
                | [""] => "./"
                | "" :: _ => "./" ++ joinStrings "/" rem
                | first :: _ =>
                  if needsDotSlash first then
                    "./" ++ joinStrings "/" rem
                  else
                    joinStrings "/" rem
              else
                let upSegs := List.replicate ups ".."
                joinStrings "/" (upSegs ++ rem)
            some (pathPart ++ queryAndFrag)
    | _, _ => none

/-!
## Validated Immutable Setters & WHATWG DOM Setters (§6.1)
-/

/-- Return whether a character is disallowed in strict {lit}`setHost` / {lit}`setHostname` inputs
(C0 controls including tab/newline/CR, or authority/path delimiters {lit}`'/'`, {lit}`'?'`,
{lit}`'#'`, {lit}`'\\'`, {lit}`'@'`). -/
def isStrictHostForbiddenChar (c : Char) : Bool :=
  c.toNat ≤ 0x1F || c == '/' || c == '?' || c == '#' || c == '\\' || c == '@'

/-- Split a strict {lit}`host[:port]` string into {lit}`(hostPart, portPart?)`, handling IPv6
bracket literals. Returns an error on malformed bracket syntax. -/
def splitStrictHostPort (input : String) : Except ParseError (String × Option String) :=
  match input.toList with
  | '[' :: rest =>
    let rec findClose (acc : List Char) : List Char → Except ParseError (String × Option String)
      | [] => .error .invalidIpv6Address
      | ']' :: after =>
        let hostStr := String.ofList ((']' :: acc).reverse)
        match after with
        | [] => .ok (hostStr, none)
        | ':' :: portChars => .ok (hostStr, some (String.ofList portChars))
        | _ => .error .invalidIpv6Address
      | c :: cs => findClose (c :: acc) cs
    findClose ['['] rest
  | cs =>
    let rec splitColon (acc : List Char) : List Char → String × Option String
      | [] => (String.ofList acc.reverse, none)
      | ':' :: portChars => (String.ofList acc.reverse, some (String.ofList portChars))
      | c :: rest => splitColon (c :: acc) rest
    .ok (splitColon [] cs)

/-- Validate and change the URL scheme (without trailing {lit}`':'`), strictly validating the
entire input string without tab/newline stripping or truncation and enforcing WHATWG §4.3
scheme transition rules. -/
def setScheme (u : Url) (newScheme : String) : Except ParseError Url :=
  match newScheme.toList with
  | [] => .error .invalidScheme
  | first :: rest =>
    if !isAsciiAlpha first ||
       !rest.all (fun c => isAsciiAlphanum c || c == '+' || c == '-' || c == '.') then
      .error .invalidScheme
    else
      let lower := toAsciiLower newScheme
      let curSpecial := isSpecialScheme u.scheme
      let newSpecial := isSpecialScheme lower
      if curSpecial != newSpecial then
        .error .setSchemeFailed
      else if (u.includesCredentials || u.port.isSome) && lower == "file" then
        .error .setSchemeFailed
      else if u.scheme == "file" &&
              (match u.host with | some h => h.isEmptyHost | none => true) then
        .error .setSchemeFailed
      else
        let newPort := if u.port == defaultPortForScheme lower then none else u.port
        .ok { u with scheme := lower, port := newPort }

/-- WHATWG §6.1 {lit}`protocol` setter: parses {lit}`newProtocol ++ ":"` with {lit}`schemeStart`
state override, leaving the URL unchanged on failure. -/
def setProtocol (u : Url) (newProtocol : String) : Url :=
  (basicUrlParse (newProtocol ++ ":") none (some u) (some .schemeStart)).url

/-- Set the username component (percent-encoded with {name}`EncodeSet.userinfo`), failing if the
URL cannot have a username, password, or port. -/
def setUsername (u : Url) (newUsername : String) : Except ParseError Url :=
  if u.cannotHaveUsernamePasswordPort then
    .error .invalidAuthority
  else
    .ok { u with username := percentEncode .userinfo newUsername }

/-- WHATWG §6.1 {lit}`username` setter (leaves the URL unchanged when credentials are disallowed). -/
def setUsernameWhatwg (u : Url) (newUsername : String) : Url :=
  match u.setUsername newUsername with
  | .ok u' => u'
  | .error _ => u

/-- Set the password component (percent-encoded with {name}`EncodeSet.userinfo`), failing if the
URL cannot have a username, password, or port. -/
def setPassword (u : Url) (newPassword : String) : Except ParseError Url :=
  if u.cannotHaveUsernamePasswordPort then
    .error .invalidAuthority
  else
    .ok { u with password := percentEncode .userinfo newPassword }

/-- WHATWG §6.1 {lit}`password` setter (leaves the URL unchanged when credentials are disallowed). -/
def setPasswordWhatwg (u : Url) (newPassword : String) : Url :=
  match u.setPassword newPassword with
  | .ok u' => u'
  | .error _ => u

/-- Strictly validate and set the hostname component (without port) on a hierarchical URL,
rejecting C0/tab/newline, path/query/fragment delimiters, and unbracketed {lit}`':'`. -/
def setHostname (u : Url) (newHostname : String) : Except ParseError Url :=
  if u.cannotBeABase then
    .error .setHostOnCannotBeABaseUrl
  else if newHostname.toList.any isStrictHostForbiddenChar then
    .error .invalidDomainCharacter
  else if newHostname.startsWith "[" then
    match Host.parseWhatwg newHostname (!isSpecialScheme u.scheme) with
    | .error e => .error e
    | .ok h => .ok { u with host := some h }
  else if newHostname.toList.contains ':' then
    .error .invalidDomainCharacter
  else if u.scheme == "file" then
    if newHostname.isEmpty then
      .ok { u with host := some (.domain "") }
    else
      match Host.parseWhatwg newHostname false with
      | .error e => .error e
      | .ok h =>
        let h' := if h == .domain "localhost" then .domain "" else h
        .ok { u with host := some h' }
  else if isSpecialScheme u.scheme then
    if newHostname.isEmpty then
      .error .emptyHost
    else
      match Host.parseWhatwg newHostname false with
      | .error e => .error e
      | .ok h => .ok { u with host := some h }
  else
    if newHostname.isEmpty then
      if u.includesCredentials || u.port.isSome then
        .error .emptyHost
      else
        .ok { u with host := some (.opaque "") }
    else
      match Host.parseWhatwg newHostname true with
      | .error e => .error e
      | .ok h => .ok { u with host := some h }

/-- WHATWG §6.1 {lit}`hostname` setter (leaves the URL unchanged on failure). -/
def setHostnameWhatwg (u : Url) (newHostname : String) : Url :=
  if u.cannotBeABase then u
  else (basicUrlParse newHostname none (some u) (some .hostname)).url

/-- Set or clear the numeric port, normalizing the scheme's default port to {lit}`none`.
Fails if the URL cannot have a port. -/
def setPort (u : Url) (newPort : Option UInt16) : Except ParseError Url :=
  if u.cannotHaveUsernamePasswordPort then
    .error .invalidAuthority
  else
    match newPort with
    | none => .ok { u with port := none }
    | some p =>
      if defaultPortForScheme u.scheme == some p then
        .ok { u with port := none }
      else
        .ok { u with port := some p }

/-- Strictly validate and set or clear the port from a string. The empty string clears the port;
otherwise every character must be an ASCII decimal digit and the numeric value must be at most
{lit}`65535`. -/
def setPortStr (u : Url) (newPort : String) : Except ParseError Url :=
  if u.cannotHaveUsernamePasswordPort then
    .error .invalidAuthority
  else if newPort.isEmpty then
    .ok { u with port := none }
  else
    match parseDecimalDigits newPort with
    | none => .error .invalidPort
    | some n =>
      if n > 65535 then
        .error .invalidPort
      else
        u.setPort (some (UInt16.ofNat n))

/-- WHATWG §6.1 {lit}`port` setter (uses permissive state override and leaves the URL unchanged
on failure). -/
def setPortWhatwg (u : Url) (newPort : String) : Url :=
  if u.cannotHaveUsernamePasswordPort then u
  else if newPort.isEmpty then { u with port := none }
  else (basicUrlParse newPort none (some u) (some .port)).url

/-- Strictly validate and set the host (and optional {lit}`:port`) component on a hierarchical URL,
rejecting C0/tab/newline, path/query/fragment delimiters, or malformed trailing ports without
silent truncation or partial mutation. -/
def setHost (u : Url) (newHost : String) : Except ParseError Url :=
  if u.cannotBeABase then
    .error .setHostOnCannotBeABaseUrl
  else if newHost.toList.any isStrictHostForbiddenChar then
    .error .invalidDomainCharacter
  else do
    let (hostPart, portPart?) ← splitStrictHostPort newHost
    if u.scheme == "file" then
      if portPart?.isSome then
        .error .invalidPort
      else
        u.setHostname hostPart
    else
      match portPart? with
      | none => u.setHostname hostPart
      | some pStr =>
        if hostPart.isEmpty then
          .error .emptyHost
        else if pStr.isEmpty then
          .error .invalidPort
        else do
          let u1 ← u.setHostname hostPart
          u1.setPortStr pStr

/-- WHATWG §6.1 {lit}`host` setter (preserves in-place host update even if a trailing port overflows). -/
def setHostWhatwg (u : Url) (newHost : String) : Url :=
  if u.cannotBeABase then u
  else (basicUrlParse newHost none (some u) (some .host)).url

/-- WHATWG §6.1 {lit}`pathname` setter: replaces hierarchical path segments using the
{lit}`pathStart` state override; leaves cannot-be-a-base URLs unchanged. -/
def setPathname (u : Url) (newPath : String) : Url :=
  if u.cannotBeABase then u
  else
    let cleared := { u with path := .segments [] }
    (basicUrlParse newPath none (some cleared) (some .pathStart)).url

/-- Set or clear the query component (without stripping a leading {lit}`'?'`). -/
def setQuery (u : Url) (newQuery : Option String) : Url :=
  match newQuery with
  | none => { u with query := none }
  | some q =>
    let cleared := { u with query := some "" }
    (basicUrlParse q none (some cleared) (some .query)).url

/-- WHATWG §6.1 {lit}`search` setter: clears query on empty string, strips a single optional
leading {lit}`'?'`, and parses with the {lit}`query` state override. -/
def setSearch (u : Url) (newSearch : String) : Url :=
  if newSearch.isEmpty then
    { u with query := none }
  else
    let input :=
      match newSearch.toList with
      | '?' :: rest => String.ofList rest
      | _ => newSearch
    let cleared := { u with query := some "" }
    (basicUrlParse input none (some cleared) (some .query)).url

/-- Set or clear the fragment component (without stripping a leading {lit}`'#'`). -/
def setFragment (u : Url) (newFragment : Option String) : Url :=
  match newFragment with
  | none => { u with fragment := none }
  | some f =>
    let cleared := { u with fragment := some "" }
    (basicUrlParse f none (some cleared) (some .fragment)).url

/-- WHATWG §6.1 {lit}`hash` setter: clears fragment on empty string, strips a single optional
leading {lit}`'#'`, and parses with the {lit}`fragment` state override. -/
def setHash (u : Url) (newHash : String) : Url :=
  if newHash.isEmpty then
    { u with fragment := none }
  else
    let input :=
      match newHash.toList with
      | '#' :: rest => String.ofList rest
      | _ => newHash
    let cleared := { u with fragment := some "" }
    (basicUrlParse input none (some cleared) (some .fragment)).url

/-- Return a copy of the URL with its query component removed. -/
def withoutQuery (u : Url) : Url :=
  { u with query := none }

/-- Return a copy of the URL with its fragment component removed. -/
def withoutFragment (u : Url) : Url :=
  { u with fragment := none }

/-!
## Ergonomic Query & Path-Segment Helpers
-/

/-- Look up the first value associated with {lit}`key` in the URL's query pairs. -/
def queryGet? (u : Url) (key : String) : Option String :=
  Query.get? u.queryPairs key

/-- Return all values associated with {lit}`key` in the URL's query pairs, in order. -/
def queryGetAll (u : Url) (key : String) : List String :=
  Query.getAll u.queryPairs key

/-- Replace the URL's query string with the serialized {lit}`application/x-www-form-urlencoded`
pairs (clearing {lit}`query` to {lit}`none` when {lit}`pairs` is empty). -/
def setQueryPairs (u : Url) (pairs : List (String × String)) : Url :=
  if pairs.isEmpty then
    { u with query := none }
  else
    { u with query := some (Query.serialize pairs) }

/-- Append a {lit}`(key, value)` pair to the URL's query parameters. -/
def appendQueryPair (u : Url) (key value : String) : Url :=
  u.setQueryPairs (Query.appendPair u.queryPairs key value)

/-- Set {lit}`key` to {lit}`value` in the URL's query parameters, replacing the first occurrence
and removing duplicates (or appending if absent). -/
def setQueryPair (u : Url) (key value : String) : Url :=
  u.setQueryPairs (Query.setPair u.queryPairs key value)

/-- Remove all query parameters matching {lit}`key` from the URL. -/
def removeQueryKey (u : Url) (key : String) : Url :=
  u.setQueryPairs (Query.removeKey u.queryPairs key)

/-- Percent-encode a single hierarchical path segment using {name}`EncodeSet.path`, additionally
escaping {lit}`'/'` (and {lit}`'\\'` on special schemes) so the segment cannot inject extra separators. -/
def encodePathSegment (isSpecial : Bool) (seg : String) : String :=
  let rec go (acc : List Char) : List Char → String
    | [] => String.ofList acc.reverse
    | '/' :: rest => go ('F' :: '2' :: '%' :: acc) rest
    | '\\' :: rest =>
      if isSpecial then go ('C' :: '5' :: '%' :: acc) rest
      else go ('\\' :: acc) rest
    | c :: rest => go (pushPercentEncodedChar .path c acc) rest
  go [] seg.toList

/-- Append a single percent-encoded path segment to a hierarchical URL, replacing a trailing
empty segment (e.g. on root {lit}`"/"`). Fails with {name}`ParseError.setHostOnCannotBeABaseUrl`
on cannot-be-a-base URLs. -/
def pushPathSegment (u : Url) (seg : String) : Except ParseError Url :=
  match u.path with
  | .opaque _ => .error .setHostOnCannotBeABaseUrl
  | .segments segs =>
    let encoded := encodePathSegment (isSpecialScheme u.scheme) seg
    let baseSegs :=
      match segs.reverse with
      | "" :: restRev => restRev.reverse
      | _ => segs
    .ok { u with path := .segments (baseSegs ++ [encoded]) }

/-- Remove the last path segment from a hierarchical URL (preserving a leading Windows drive
letter on {lit}`file:` URLs and keeping root {lit}`[""]` on special or hostless URLs). Fails with
{name}`ParseError.setHostOnCannotBeABaseUrl` on cannot-be-a-base URLs. -/
def popPathSegment (u : Url) : Except ParseError Url :=
  match u.path with
  | .opaque _ => .error .setHostOnCannotBeABaseUrl
  | .segments segs =>
    let shortened := (shortenPathArray u.scheme segs.toArray).toList
    let finalSegs :=
      if shortened.isEmpty && (isSpecialScheme u.scheme || u.host.isNone) then [""]
      else shortened
    .ok { u with path := .segments finalSegs }

/-- Replace all hierarchical path segments of a URL, percent-encoding each segment with
{name}`EncodeSet.path` (normalizing an empty segment list to {lit}`[""]` on special or hostless
URLs). Fails with {name}`ParseError.setHostOnCannotBeABaseUrl` on cannot-be-a-base URLs. -/
def setPathSegments (u : Url) (segs : List String) : Except ParseError Url :=
  match u.path with
  | .opaque _ => .error .setHostOnCannotBeABaseUrl
  | .segments _ =>
    let encoded := segs.map (encodePathSegment (isSpecialScheme u.scheme))
    let finalSegs :=
      if encoded.isEmpty && (isSpecialScheme u.scheme || u.host.isNone) then [""]
      else encoded
    .ok { u with path := .segments finalSegs }

/-!
## JSON Serialization
-/

instance : Lean.ToJson Url where
  toJson u := Lean.Json.str u.format

instance : Lean.FromJson Url where
  fromJson? j := do
    let s ← j.getStr?
    match Url.parse s with
    | .ok u => .ok u
    | .error e => .error s!"invalid URL: {e}"

end Url
