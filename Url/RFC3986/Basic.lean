module

public import Lean.Data.Json.FromToJson
public import Url.Error
public import Url.Percent
public import Url.Host

@[expose] public section

namespace Url.RFC3986

/-!
# RFC 3986 URI & RFC 3987 IRI Representation, Parsing, Validation & Formatting

Core {lit}`Reference` and {lit}`Authority` structures with infallible RFC 3986 §3
decomposition, §5.3 recomposition, fragment splitting and stripping, immutable
component builders, and strict RFC 3986 URI / URI-reference and RFC 3987 IRI /
IRI-reference validators and parsers.
-/

/-- Parsed RFC 3986 URI / RFC 3987 IRI reference. -/
@[ext] structure Reference where
  /-- Optional scheme component (without trailing {lit}`':'`). -/
  scheme : Option String := none
  /-- Optional raw authority component (without leading {lit}`"//"`). -/
  authority : Option String := none
  /-- Path component (may be empty). -/
  path : String := ""
  /-- Optional query component (without leading {lit}`'?'`). -/
  query : Option String := none
  /-- Optional fragment component (without leading {lit}`'#'`). -/
  fragment : Option String := none
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

/-- Lexicographic comparison for {name}`Option` values ({lit}`none < some _`). -/
def compareOpt {α : Type} [Ord α] : Option α → Option α → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => compare a b

instance : Ord Reference where
  compare a b :=
    match compareOpt a.scheme b.scheme with
    | .eq =>
      match compareOpt a.authority b.authority with
      | .eq =>
        match compare a.path b.path with
        | .eq =>
          match compareOpt a.query b.query with
          | .eq => compareOpt a.fragment b.fragment
          | ord => ord
        | ord => ord
      | ord => ord
    | ord => ord

/-- Structured RFC 3986 §3.2 authority component ({lit}`[ userinfo "@" ] host [ ":" port ]`). -/
@[ext] structure Authority where
  /-- Optional userinfo component (without trailing {lit}`'@'`). -/
  userinfo : Option String := none
  /-- Parsed host component (IPv6 literal, IPv4 address, registered name, or IPvFuture literal). -/
  host : Host
  /-- Optional decimal port number ({lit}`0`..{lit}`65535`). -/
  port : Option UInt16 := none
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

/-- Format a structured {name}`Authority` per RFC 3986 §3.2. -/
def Authority.format (a : Authority) : String :=
  let ui := match a.userinfo with
    | some u => u ++ "@"
    | none => ""
  let p := match a.port with
    | some port => ":" ++ natToDecString port.toNat
    | none => ""
  ui ++ a.host.format ++ p

instance : ToString Authority := ⟨Authority.format⟩

instance : Ord Authority where
  compare a b :=
    match compareOpt a.userinfo b.userinfo with
    | .eq =>
      match compare a.host b.host with
      | .eq => compareOpt a.port b.port
      | ord => ord
    | ord => ord

/-!
## Character Classification (RFC 3986 §2–§3 & RFC 3987 §2.2)
-/

/-- Return whether a character is valid as the first character of an RFC 3986 §3.1 scheme
(strict ASCII {lit}`ALPHA`). -/
def isSchemeFirst (c : Char) : Bool :=
  isAsciiAlpha c

/-- Return whether a character is valid as a subsequent character of an RFC 3986 §3.1 scheme
(strict ASCII {lit}`ALPHA / DIGIT / "+" / "-" / "."`). -/
def isSchemeChar (c : Char) : Bool :=
  isAsciiAlphanum c || c == '+' || c == '-' || c == '.'

/-- RFC 3986 §2.3 {lit}`unreserved` character ({lit}`ALPHA / DIGIT / "-" / "." / "_" / "~"`). -/
def isUnreserved (c : Char) : Bool :=
  isAsciiAlphanum c || c == '-' || c == '.' || c == '_' || c == '~'

/-- RFC 3986 §2.2 {lit}`sub-delims` character
({lit}`"!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="`). -/
def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' ||
  c == '*' || c == '+' || c == ',' || c == ';' || c == '='

/-- RFC 3986 §3.3 {lit}`pchar` excluding {lit}`pct-encoded`
({lit}`unreserved / sub-delims / ":" / "@"`). -/
def isPcharNoPct (c : Char) : Bool :=
  isUnreserved c || isSubDelim c || c == ':' || c == '@'

/-- RFC 3986 §3.4–§3.5 {lit}`query` / {lit}`fragment` character excluding {lit}`pct-encoded`
({lit}`pchar / "/" / "?"`). -/
def isQueryOrFragChar (c : Char) : Bool :=
  isPcharNoPct c || c == '/' || c == '?'

/-- RFC 3986 §3.2.1 {lit}`userinfo` character excluding {lit}`pct-encoded`
({lit}`unreserved / sub-delims / ":"`). -/
def isUserinfoChar (c : Char) : Bool :=
  isUnreserved c || isSubDelim c || c == ':'

/-- RFC 3987 §2.2 {lit}`ucschar` character class permitted in IRI components. -/
def isUcsChar (c : Char) : Bool :=
  let n := c.toNat
  if n < 0xA0 then false
  else
    (n ≤ 0xD7FF) ||
    (0xF900 ≤ n && n ≤ 0xFDCF) ||
    (0xFDF0 ≤ n && n ≤ 0xFFEF) ||
    (0x10000 ≤ n && n ≤ 0xDFFFD && n % 0x10000 ≤ 0xFFFD) ||
    (0xE1000 ≤ n && n ≤ 0xEFFFD)

/-- RFC 3987 §2.2 {lit}`iprivate` private-use character class permitted only in IRI queries. -/
def isIPrivate (c : Char) : Bool :=
  let n := c.toNat
  if n < 0xE000 then false
  else
    (n ≤ 0xF8FF) ||
    (0xF0000 ≤ n && n ≤ 0xFFFFD) ||
    (0x100000 ≤ n && n ≤ 0x10FFFD)

/-!
## Fast Kernel-Reducible Structural Splitting & Parsing (RFC 3986 §3 & §5.3)
-/

/-- Split a character list at the first occurrence of {lit}`sep`, accumulating the prefix in reverse. -/
def splitOnceGo (sep : Char) (before : List Char) : List Char → Option (String × String)
  | [] => none
  | c :: rest =>
    if c == sep then
      some (String.ofList before.reverse, String.ofList rest)
    else
      splitOnceGo sep (c :: before) rest

/-- Split a string at the first occurrence of {lit}`sep` into {lit}`(before, after)`. -/
def splitOnce (s : String) (sep : Char) : Option (String × String) :=
  splitOnceGo sep [] s.toList

/-- Split a URI string at the first {lit}`'#'` into {lit}`(withoutFragment, fragment?)`. -/
def splitFragment (s : String) : String × Option String :=
  match splitOnce s '#' with
  | some (base, frag) => (base, some frag)
  | none => (s, none)

/-- Return the URI string without any {lit}`'#'` fragment component. -/
def stripFragment (s : String) : String :=
  (splitFragment s).1

/-- Extract a leading RFC 3986 §3.1 scheme and remainder before the first {lit}`':'`, if valid. -/
def parseScheme (s : String) : Option (String × String) :=
  match splitOnce s ':' with
  | none => none
  | some (cand, rest) =>
    match cand.toList with
    | [] => none
    | c :: cs =>
      if isSchemeFirst c && cs.all isSchemeChar then
        some (cand, rest)
      else
        none

/-- Return whether string {lit}`s` starts with prefix {lit}`p`. -/
def hasPrefix (s p : String) : Bool :=
  p.toList.isPrefixOf s.toList

/-- Drop the first {lit}`n` characters from string {lit}`s`. -/
def dropChars (s : String) (n : Nat) : String :=
  String.ofList (s.toList.drop n)

/-- Infallibly decompose a URI / IRI reference into its RFC 3986 §3 / Appendix B components. -/
def parse (s : String) : Reference :=
  let (beforeFrag, fragment) := splitFragment s
  let (beforeQuery, query) :=
    match splitOnce beforeFrag '?' with
    | some (b, q) => (b, some q)
    | none => (beforeFrag, none)
  let (scheme, afterScheme) :=
    match parseScheme beforeQuery with
    | some (sc, r) => (some sc, r)
    | none => (none, beforeQuery)
  let (authority, path) :=
    if hasPrefix afterScheme "//" then
      let rest := dropChars afterScheme 2
      match splitOnce rest '/' with
      | some (auth, p) => (some auth, "/" ++ p)
      | none => (some rest, "")
    else
      (none, afterScheme)
  { scheme, authority, path, query, fragment }

/-- Format a parsed {name}`Reference` back into a string per RFC 3986 §5.3. -/
def Reference.format (u : Reference) : String :=
  let s1 := match u.scheme with | some sc => sc ++ ":" | none => ""
  let s2 := match u.authority with | some auth => "//" ++ auth | none => ""
  let s3 := u.path
  let s4 := match u.query with | some q => "?" ++ q | none => ""
  let s5 := match u.fragment with | some f => "#" ++ f | none => ""
  s1 ++ s2 ++ s3 ++ s4 ++ s5

/-- Format a parsed {name}`Reference` back into a string per RFC 3986 §5.3. -/
abbrev format := Reference.format

instance : ToString Reference := ⟨Reference.format⟩

/-- Return whether a fragment string is a plain-name identifier (non-empty and not starting with {lit}`'/'`). -/
def isPlainNameFragment (frag : String) : Bool :=
  !frag.isEmpty && !hasPrefix frag "/"

/-- Return whether a URI string is absolute (has a valid RFC 3986 scheme). -/
def isAbsolute (s : String) : Bool :=
  (parse s).scheme.isSome

/-- Replace the {lit}`scheme` component of a {name}`Reference`. -/
def Reference.withScheme (u : Reference) (scheme : Option String) : Reference :=
  { u with scheme }

/-- Replace the {lit}`authority` component of a {name}`Reference`. -/
def Reference.withAuthority (u : Reference) (authority : Option String) : Reference :=
  { u with authority }

/-- Replace the {lit}`path` component of a {name}`Reference`. -/
def Reference.withPath (u : Reference) (path : String) : Reference :=
  { u with path }

/-- Replace the {lit}`query` component of a {name}`Reference`. -/
def Reference.withQuery (u : Reference) (query : Option String) : Reference :=
  { u with query }

/-- Remove any {lit}`query` component from a {name}`Reference`. -/
def Reference.withoutQuery (u : Reference) : Reference :=
  { u with query := none }

/-- Replace the {lit}`fragment` component of a {name}`Reference`. -/
def Reference.withFragment (u : Reference) (fragment : Option String) : Reference :=
  { u with fragment }

/-- Remove any {lit}`fragment` component from a {name}`Reference`. -/
def Reference.withoutFragment (u : Reference) : Reference :=
  { u with fragment := none }

/-- Replace the {lit}`scheme` component of a {name}`Reference`. -/
abbrev withScheme := Reference.withScheme

/-- Replace the {lit}`authority` component of a {name}`Reference`. -/
abbrev withAuthority := Reference.withAuthority

/-- Replace the {lit}`path` component of a {name}`Reference`. -/
abbrev withPath := Reference.withPath

/-- Replace the {lit}`query` component of a {name}`Reference`. -/
abbrev withQuery := Reference.withQuery

/-- Remove any {lit}`query` component from a {name}`Reference`. -/
abbrev withoutQuery := Reference.withoutQuery

/-- Replace the {lit}`fragment` component of a {name}`Reference`. -/
abbrev withFragment := Reference.withFragment

/-- Remove any {lit}`fragment` component from a {name}`Reference`. -/
abbrev withoutFragment := Reference.withoutFragment

/-!
## Strict RFC 3986 & RFC 3987 Validation and Parsing
-/

/-- Validate that every {lit}`'%'` in {lit}`s` is followed by two ASCII hexadecimal digits
per RFC 3986 §2.1 ({lit}`pct-encoded`). -/
def validatePctEncoded (s : String) : Except ParseError Unit :=
  let rec go : List Char → Except ParseError Unit
    | [] => .ok ()
    | '%' :: h1 :: h2 :: rest =>
      if isAsciiHexDigit h1 && isAsciiHexDigit h2 then go rest
      else .error .invalidPercentEncoding
    | '%' :: _ => .error .invalidPercentEncoding
    | _ :: rest => go rest
  go s.toList

/-- Validate a character list where each item is either a valid {lit}`pct-encoded` triplet
({lit}`%XX`) or a character satisfying {lit}`pred`. -/
def validateCharsWithPct (pred : Char → Bool) : List Char → Except ParseError Unit
  | [] => .ok ()
  | '%' :: h1 :: h2 :: rest =>
    if isAsciiHexDigit h1 && isAsciiHexDigit h2 then
      validateCharsWithPct pred rest
    else
      .error .invalidPercentEncoding
  | '%' :: _ => .error .invalidPercentEncoding
  | c :: rest =>
    if pred c then validateCharsWithPct pred rest
    else .error (.invalidCharacter c)

/-- Alias for {name}`isRfc3986IpvFuture`: return whether {lit}`inner` (the content inside {lit}`[...]`)
matches RFC 3986 §3.2.2 {lit}`IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )`. -/
abbrev isIpVFuture := isRfc3986IpvFuture

/-- Parse a decimal port string ({lit}`""` → {lit}`none`, {lit}`"0"`..{lit}`"65535"` → {lit}`some p`). -/
def parsePortUInt16 (s : String) : Except ParseError (Option UInt16) :=
  if s.isEmpty then .ok none
  else
    let rec go (acc : Nat) : List Char → Except ParseError (Option UInt16)
      | [] => .ok (some (UInt16.ofNat acc))
      | c :: rest =>
        if isAsciiDigit c then
          let next := acc * 10 + (c.toNat - '0'.toNat)
          if next > 65535 then .error .invalidPort
          else go next rest
        else
          .error .invalidPort
    go 0 s.toList

/-- Parse an RFC 3986 §3.2 authority string ({lit}`[ userinfo "@" ] host [ ":" port ]`)
into a structured {name}`Authority`, validating userinfo characters, delegating host
parsing to {name}`Host.parseRfc3986`, and parsing an empty or {lit}`0`..{lit}`65535` decimal port. -/
def Authority.parseStrict (s : String) : Except ParseError Authority := do
  let (userinfo?, hostport) :=
    match splitOnce s '@' with
    | some (ui, hp) => (some ui, hp)
    | none => (none, s)
  match userinfo? with
  | some ui => validateCharsWithPct isUserinfoChar ui.toList
  | none => pure ()
  match hostport.toList with
  | '[' :: rest =>
    match splitOnceGo ']' [] rest with
    | none => .error .invalidIpv6Address
    | some (inner, afterClose) =>
      let host ← Host.parseRfc3986 ("[" ++ inner ++ "]")
      let port ←
        match afterClose.toList with
        | [] => .ok none
        | ':' :: portChars => parsePortUInt16 (String.ofList portChars)
        | _ => .error .invalidAuthority
      .ok { userinfo := userinfo?, host, port }
  | _ =>
    match splitOnce hostport ':' with
    | some (h, p) =>
      let host ← Host.parseRfc3986 h
      let port ← parsePortUInt16 p
      .ok { userinfo := userinfo?, host, port }
    | none =>
      let host ← Host.parseRfc3986 hostport
      .ok { userinfo := userinfo?, host, port := none }

/-- Parse the optional authority component of a {name}`Reference` into a structured {name}`Authority`. -/
def Reference.parseAuthority? (u : Reference) : Option (Except ParseError Authority) :=
  u.authority.map Authority.parseStrict

/-- Validate an RFC 3986 §3.2 {lit}`authority` or RFC 3987 §2.2 {lit}`iauthority` component. -/
def validateAuthority (allowIri : Bool) (auth : String) : Except ParseError Unit := do
  let (userinfo?, hostport) :=
    match splitOnce auth '@' with
    | some (ui, hp) => (some ui, hp)
    | none => (none, auth)
  match userinfo? with
  | some ui =>
    validateCharsWithPct (fun c => isUserinfoChar c || (allowIri && isUcsChar c)) ui.toList
  | none => pure ()
  match hostport.toList with
  | '[' :: rest =>
    match splitOnceGo ']' [] rest with
    | none => .error .invalidIpv6Address
    | some (inner, afterClose) =>
      if !isIpVFuture inner then
        match Ipv6Addr.parse inner with
        | .ok _ => pure ()
        | .error e => .error e
      match afterClose.toList with
      | [] => .ok ()
      | ':' :: portChars =>
        if portChars.all isAsciiDigit then .ok ()
        else .error .invalidPort
      | _ => .error .invalidAuthority
  | _ =>
    match splitOnce hostport ':' with
    | some (h, p) =>
      if !p.toList.all isAsciiDigit then
        .error .invalidPort
      else
        validateCharsWithPct
          (fun c => isRfc3986RegNameChar c || (allowIri && isUcsChar c)) h.toList
    | none =>
      validateCharsWithPct
        (fun c => isRfc3986RegNameChar c || (allowIri && isUcsChar c)) hostport.toList

/-- Validate the path component of a {name}`Reference` against the RFC 3986 §3.3 / RFC 3987 §2.2
path productions ({lit}`path-abempty`, {lit}`path-absolute`, {lit}`path-noscheme`,
{lit}`path-rootless`, and {lit}`path-empty`). -/
def validatePath (allowIri : Bool) (hasScheme hasAuth : Bool) (path : String) :
    Except ParseError Unit :=
  let isPathChar (c : Char) : Bool := isPcharNoPct c || (allowIri && isUcsChar c)
  let isPathOrSlash (c : Char) : Bool := c == '/' || isPathChar c
  if hasAuth then
    if path.isEmpty then .ok ()
    else if hasPrefix path "/" then
      validateCharsWithPct isPathOrSlash path.toList
    else
      .error .invalidAuthority
  else if hasScheme then
    if path.isEmpty then .ok ()
    else if hasPrefix path "//" then
      .error .invalidAuthority
    else
      validateCharsWithPct isPathOrSlash path.toList
  else
    if path.isEmpty then .ok ()
    else if hasPrefix path "//" then
      .error .invalidAuthority
    else if hasPrefix path "/" then
      validateCharsWithPct isPathOrSlash path.toList
    else
      -- path-noscheme: first segment (segment-nz-nc) must not contain ':'
      match splitOnce path '/' with
      | some (firstSeg, rest) => do
        validateCharsWithPct (fun c => isPathChar c && c != ':') firstSeg.toList
        validateCharsWithPct isPathOrSlash rest.toList
      | none =>
        validateCharsWithPct (fun c => isPathChar c && c != ':') path.toList

/-- Validate all components of a parsed {name}`Reference` per RFC 3986 ({lit}`allowIri = false`)
or RFC 3987 ({lit}`allowIri = true`). -/
def validateReference (allowIri : Bool) (u : Reference) : Except ParseError Unit := do
  match u.scheme with
  | some sc =>
    match sc.toList with
    | c :: cs =>
      if !(isSchemeFirst c && cs.all isSchemeChar) then
        .error .invalidScheme
    | [] => .error .invalidScheme
  | none => pure ()
  match u.authority with
  | some auth => validateAuthority allowIri auth
  | none => pure ()
  validatePath allowIri u.scheme.isSome u.authority.isSome u.path
  match u.query with
  | some q =>
    validateCharsWithPct
      (fun c => isQueryOrFragChar c || (allowIri && (isUcsChar c || isIPrivate c))) q.toList
  | none => pure ()
  match u.fragment with
  | some f =>
    validateCharsWithPct (fun c => isQueryOrFragChar c || (allowIri && isUcsChar c)) f.toList
  | none => pure ()

/-- Strictly parse and validate an RFC 3986 {lit}`URI-reference` ({lit}`URI / relative-ref`). -/
def parseStrict (s : String) : Except ParseError Reference := do
  let u := parse s
  validateReference false u
  .ok u

/-- Strictly parse and validate an RFC 3986 {lit}`URI` (requiring a scheme). -/
def parseAbsolute (s : String) : Except ParseError Reference := do
  let u ← parseStrict s
  if u.scheme.isSome then .ok u
  else .error .missingSchemeNonRelativeUrl

/-- Strictly parse and validate an RFC 3987 {lit}`IRI-reference` ({lit}`IRI / irelative-ref`),
allowing {lit}`ucschar` in {lit}`iuserinfo`, {lit}`ireg-name`, {lit}`ipath`, {lit}`iquery`,
and {lit}`ifragment`, plus {lit}`iprivate` in {lit}`iquery`. -/
def parseIriReference (s : String) : Except ParseError Reference := do
  let u := parse s
  validateReference true u
  .ok u

/-- Strictly parse and validate an RFC 3987 {lit}`IRI` (requiring a scheme). -/
def parseIri (s : String) : Except ParseError Reference := do
  let u ← parseIriReference s
  if u.scheme.isSome then .ok u
  else .error .missingSchemeNonRelativeUrl

/-- Return whether {lit}`s` is a syntactically valid RFC 3986 {lit}`URI-reference`. -/
def isValidReference (s : String) : Bool :=
  match parseStrict s with
  | .ok _ => true
  | .error _ => false

/-- Return whether {lit}`s` is a syntactically valid RFC 3986 {lit}`URI` (with a scheme). -/
def isValidUri (s : String) : Bool :=
  match parseAbsolute s with
  | .ok _ => true
  | .error _ => false

/-- Alias of {name}`isValidUri`: return whether {lit}`s` is a syntactically valid RFC 3986 {lit}`URI`. -/
abbrev isValidAbsolute := isValidUri

/-- Return whether {lit}`s` is a syntactically valid RFC 3987 {lit}`IRI-reference`. -/
def isValidIriReference (s : String) : Bool :=
  match parseIriReference s with
  | .ok _ => true
  | .error _ => false

/-- Return whether {lit}`s` is a syntactically valid RFC 3987 {lit}`IRI` (with a scheme). -/
def isValidIri (s : String) : Bool :=
  match parseIri s with
  | .ok _ => true
  | .error _ => false

instance : Lean.ToJson Reference where
  toJson u := Lean.Json.str u.format

instance : Lean.FromJson Reference where
  fromJson? j := do
    let s ← j.getStr?
    match parseStrict s with
    | .ok u => .ok u
    | .error e => .error ("invalid RFC 3986 reference: " ++ e.description)

end Url.RFC3986
