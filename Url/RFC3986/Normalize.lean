module

public import Url.RFC3986.Basic

@[expose] public section

namespace Url.RFC3986

/-!
# RFC 3986 §5.2.4 Dot-Segment Removal & §6.2.2–§6.2.3 Normalization

Linear-time {lit}`remove_dot_segments`, syntax-based normalization (scheme and host
case normalization, percent-encoding normalization, path dot-segment removal), and
scheme-based default and empty port removal.
-/

/-- Collect characters from a path up to (but excluding) the next {lit}`'/'`. -/
def takeUntilSlash : List Char → List Char → List Char × List Char
  | acc, [] => (acc.reverse, [])
  | acc, '/' :: rest => (acc.reverse, '/' :: rest)
  | acc, c :: rest => takeUntilSlash (c :: acc) rest

/-- RFC 3986 §5.2.4 {lit}`remove_dot_segments`, operating in linear time directly on {name}`List` {name}`Char`. -/
def removeDotSegments (input : String) : String :=
  let rec step (fuel : Nat) (inp : List Char) (out : List (List Char)) : String :=
    match fuel with
    | 0 => String.ofList out.reverse.flatten
    | fuel' + 1 =>
      match inp with
      | [] => String.ofList out.reverse.flatten
      | '.' :: '.' :: '/' :: rest => step fuel' rest out
      | '.' :: '/' :: rest => step fuel' rest out
      | '/' :: '.' :: '/' :: rest => step fuel' ('/' :: rest) out
      | ['/', '.'] => step fuel' ['/'] out
      | '/' :: '.' :: '.' :: '/' :: rest =>
        let out' := match out with | [] => [] | _ :: tl => tl
        step fuel' ('/' :: rest) out'
      | ['/', '.', '.'] =>
        let out' := match out with | [] => [] | _ :: tl => tl
        step fuel' ['/'] out'
      | ['.'] | ['.', '.'] => step fuel' [] out
      | '/' :: rest =>
        let (segBody, rem) := takeUntilSlash [] rest
        step fuel' rem (('/' :: segBody) :: out)
      | c :: rest =>
        let (segBody, rem) := takeUntilSlash [c] rest
        step fuel' rem (segBody :: out)
  let cs := input.toList
  step (cs.length + 4) cs []

/-- Well-known default ports per RFC 3986 §6.2.3 (the scheme must already be lowercase ASCII). -/
def defaultPort? : Option String → Option String
  | some "http" => some "80"
  | some "https" => some "443"
  | some "ws" => some "80"
  | some "wss" => some "443"
  | some "ftp" => some "21"
  | _ => none

/-- Split an authority {lit}`host[:port]` into {lit}`(host, port?)`, handling IPv6 {lit}`[...]` literals. -/
def splitHostPort (hostport : String) : String × Option String :=
  match hostport.toList with
  | '[' :: rest =>
    match splitOnceGo ']' ['['] rest with
    | some (bracketedPrefix, afterClose) =>
      let host := bracketedPrefix ++ "]"
      match afterClose.toList with
      | ':' :: portChars => (host, some (String.ofList portChars))
      | _ => (host, none)
    | none => (hostport, none)
  | _ =>
    match splitOnce hostport ':' with
    | some (h, p) => (h, some p)
    | none => (hostport, none)

/-- Canonicalize a non-empty all-ASCII-digit port string by stripping leading {lit}`'0'`s
(leaving {lit}`"0"` for all-zero inputs), returning {lit}`none` if empty or non-numeric. -/
def canonicalPortDigits (p : String) : Option String :=
  let cs := p.toList
  if cs.isEmpty || !cs.all isAsciiDigit then none
  else
    match cs.dropWhile (· == '0') with
    | [] => some "0"
    | stripped => some (String.ofList stripped)

/-- Normalize an authority {lit}`[userinfo@]host[:port]` per RFC 3986 §6.2.2 and §6.2.3:
lowercase ASCII host / IPv6 hex, normalize percent-escapes, and strip empty or scheme-default
ports (including leading-zero default ports such as {lit}`:080` for {lit}`http`). -/
def normalizeAuthority (schemeLower : Option String) (auth : String) : String :=
  let (userinfoPrefix, hostport) :=
    match splitOnce auth '@' with
    | some (ui, hp) => (normalizePercent ui false ++ "@", hp)
    | none => ("", auth)
  let (rawHost, port?) := splitHostPort hostport
  let normHost := normalizePercent rawHost true
  let portSuffix :=
    match port? with
    | none => ""
    | some p =>
      let isDefault :=
        match defaultPort? schemeLower, canonicalPortDigits p with
        | some dp, some cp => dp == cp
        | _, _ => false
      if p.isEmpty || isDefault then ""
      else ":" ++ p
  userinfoPrefix ++ normHost ++ portSuffix

/-- Normalize a parsed {name}`Reference` per RFC 3986 §6.2.2 (Syntax-Based) and §6.2.3 (Scheme-Based).
Per RFC 3986 §6.2.2.3, dot-segment removal is applied only when a scheme or authority is present
so standalone relative references such as {lit}`"../a"` retain their relative meaning. Preserves
the {lit}`fragment` component verbatim for JSON Pointer / anchor decoding, and preserves path case
for non-authority schemes such as {lit}`tag:` and {lit}`urn:`. -/
def normalizeReference (u : Reference) : Reference :=
  let schemeLower := u.scheme.map toAsciiLower
  let authNorm := u.authority.map (normalizeAuthority schemeLower)
  let pathPct := normalizePercent u.path false
  let pathNorm :=
    if u.scheme.isSome || u.authority.isSome then
      removeDotSegments pathPct
    else
      pathPct
  let queryNorm := u.query.map (fun q => normalizePercent q false)
  { scheme := schemeLower
    authority := authNorm
    path := pathNorm
    query := queryNorm
    fragment := u.fragment }

/-- Normalize a URI string per RFC 3986 §6.2.2 and §6.2.3 (preserving fragment verbatim). -/
def normalize (s : String) : String :=
  (normalizeReference (parse s)).format

/-- Strip any {lit}`'#'` fragment and normalize the base URI per RFC 3986 §6.2.2 and §6.2.3. -/
def normalizeBase (s : String) : String :=
  normalize (stripFragment s)

end Url.RFC3986
