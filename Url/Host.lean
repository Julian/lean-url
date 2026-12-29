module

public import Url.Error
public import Url.Percent
public import Url.IpAddr
public import Url.Punycode

@[expose] public section

namespace Url

/-!
# URL Hosts

Host representation ({lit}`domain`, {lit}`opaque`, {lit}`ipv4`, {lit}`ipv6`), formatting,
WHATWG URL Standard §3.5 host parsing, and strict RFC 3986 §3.2.2 host parsing.
-/

/-- A parsed URL host component. -/
inductive Host where
  /-- A DNS domain name (ASCII / Punycode for WHATWG, or {lit}`reg-name` for RFC 3986). -/
  | domain (name : String)
  /-- An opaque host string for non-special schemes (e.g. {lit}`foo://bar`). -/
  | opaque (name : String)
  /-- An IPv4 address host. -/
  | ipv4 (addr : Ipv4Addr)
  /-- An IPv6 address host. -/
  | ipv6 (addr : Ipv6Addr)
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

/-- Format a {name}`Host` per WHATWG URL Standard §3.6 and RFC 3986 §3.2.2
(enclosing IPv6 addresses in square brackets). -/
def Host.format : Host → String
  | .domain name => name
  | .opaque name => name
  | .ipv4 addr => addr.format
  | .ipv6 addr => "[" ++ addr.format ++ "]"

instance : ToString Host := ⟨Host.format⟩

instance : Ord Host where
  compare a b :=
    match a, b with
    | .domain x, .domain y => compare x y
    | .domain _, _ => .lt
    | .opaque _, .domain _ => .gt
    | .opaque x, .opaque y => compare x y
    | .opaque _, _ => .lt
    | .ipv4 _, .domain _ | .ipv4 _, .opaque _ => .gt
    | .ipv4 x, .ipv4 y => compare x y
    | .ipv4 _, .ipv6 _ => .lt
    | .ipv6 x, .ipv6 y => compare x y
    | .ipv6 _, _ => .gt

/-- Return whether a character is a WHATWG URL Standard §3.1 forbidden host code point. -/
def isForbiddenHostChar (c : Char) : Bool :=
  c.toNat == 0x00 || c == '\t' || c == '\n' || c == '\r' || c == ' ' ||
  c == '#' || c == '/' || c == ':' || c == '<' || c == '>' || c == '?' ||
  c == '@' || c == '[' || c == '\\' || c == ']' || c == '^' || c == '|'

/-- Return whether a character is a WHATWG URL Standard §3.1 forbidden domain code point
(a forbidden host code point, a C0 control, {lit}`'%'`, or {lit}`U+007F`). -/
def isForbiddenDomainChar (c : Char) : Bool :=
  isForbiddenHostChar c || c.toNat ≤ 0x1F || c == '%' || c.toNat == 0x7F

/-- Parse an opaque host per WHATWG URL Standard §3.5.2, rejecting forbidden host code points
and percent-encoding bytes in the C0 control percent-encode set. -/
def parseOpaqueHost (input : String) : Except ParseError Host :=
  if input.toList.any isForbiddenHostChar then
    .error .invalidDomainCharacter
  else
    .ok (.opaque (percentEncode .c0Control input))

/-- Return whether a character is an RFC 3490 §3.1 / UTS #46 domain label separator
({lit}`'.'`, {lit}`U+3002`, {lit}`U+FF0E`, or {lit}`U+FF61`). -/
def isDomainLabelSeparator (c : Char) : Bool :=
  let v := c.toNat
  c == '.' || v == 0x3002 || v == 0xFF0E || v == 0xFF61

/-- Strictly split a domain string on RFC 3490 §3.1 / UTS #46 label separators, preserving empty labels. -/
def splitDomainLabels (s : String) : List String :=
  let rec go (cur : List Char) (acc : List String) : List Char → List String
    | [] => (String.ofList cur.reverse :: acc).reverse
    | c :: rest =>
      if isDomainLabelSeparator c then
        go [] (String.ofList cur.reverse :: acc) rest
      else
        go (c :: cur) acc rest
  go [] [] s.toList

/-- Return whether a character is a permanently immutable Unicode noncharacter
({lit}`U+FDD0`..{lit}`U+FDEF`, {lit}`U+xxFFFE`, {lit}`U+xxFFFF`), {lit}`U+FFFD`,
or a C1 control ({lit}`U+0080`..{lit}`U+009F`). -/
def isDisallowedUnicodeDomainChar (c : Char) : Bool :=
  let v := c.toNat
  v == 0xFFFD ||
  (0x80 ≤ v && v ≤ 0x9F) ||
  (0xFDD0 ≤ v && v ≤ 0xFDEF) ||
  (v &&& 0xFFFE) == 0xFFFE

/-- Convert a decoded domain string to ASCII using ASCII lowercasing, RFC 3490 §3.1 label
separator splitting, permanently disallowed Unicode noncharacter/C1 rejection, and RFC 3492
Punycode label validation/encoding. Full UTS #46 non-ASCII mapping can be supplied via
{lit}`domainToAscii?` in {lit}`Host.parseWhatwg`. -/
def domainToAsciiBasic (domain : String) : Except ParseError String :=
  if domain.isEmpty then
    .error .emptyHost
  else
    let isDisallowedChar (c : Char) : Bool :=
      isDisallowedUnicodeDomainChar c || isForbiddenDomainChar c
    if domain.toList.any isDisallowedChar then
      if domain.toList.any isDisallowedUnicodeDomainChar then .error .idnaError
      else .error .invalidDomainCharacter
    else
      let processLabel (label : String) : Except ParseError String :=
        if Punycode.isAscii label then
          let lower := toAsciiLower label
          if Punycode.hasAcePrefix lower then
            let suffix := String.ofList (lower.toList.drop 4)
            if suffix.isEmpty then
              .ok lower
            else
              match Punycode.decode suffix with
              | .error _ => .error .idnaError
              | .ok decoded =>
                if decoded.isEmpty || Punycode.isAscii decoded ||
                   decoded.toList.any (fun c => isDisallowedChar c || isDomainLabelSeparator c) then
                  .error .idnaError
                else
                  .ok lower
          else
            .ok lower
        else
          let lowered := toAsciiLower label
          match Punycode.encodeLabel lowered with
          | .error _ => .error .idnaError
          | .ok ace => .ok ace
      let rec processLabels (acc : List String) : List String → Except ParseError (List String)
        | [] => .ok acc.reverse
        | label :: rest =>
          match processLabel label with
          | .error e => .error e
          | .ok encoded => processLabels (encoded :: acc) rest
      match processLabels [] (splitDomainLabels domain) with
      | .error e => .error e
      | .ok asciiLabels =>
        let asciiDomain := joinStrings "." asciiLabels
        if asciiDomain.isEmpty then
          .error .emptyHost
        else if asciiDomain.toList.any isForbiddenDomainChar then
          .error .invalidDomainCharacter
        else
          .ok asciiDomain

/-- Parse a host per WHATWG URL Standard §3.5.1. An optional {lit}`domainToAscii?` callback
can be supplied to plug in full UTS #46 IDNA processing (such as {lit}`lean-idna`). -/
def Host.parseWhatwg (input : String) (isOpaque : Bool := false)
    (domainToAscii? : Option (String → Except ParseError String) := none) :
    Except ParseError Host :=
  let chars := input.toList
  match chars with
  | '[' :: rest =>
    match rest.reverse with
    | ']' :: innerRev =>
      let inner := String.ofList innerRev.reverse
      match Ipv6Addr.parse inner with
      | .ok addr => .ok (.ipv6 addr)
      | .error e => .error e
    | _ => .error .invalidIpv6Address
  | _ =>
    if isOpaque then
      parseOpaqueHost input
    else if input.isEmpty then
      .error .emptyHost
    else
      let domain := percentDecodeLossy input
      let asciiRes :=
        match domainToAscii? with
        | some fn => fn domain
        | none => domainToAsciiBasic domain
      match asciiRes with
      | .error e => .error e
      | .ok asciiDomain =>
        if asciiDomain.isEmpty then
          .error .emptyHost
        else if asciiDomain.toList.any isForbiddenDomainChar then
          .error .invalidDomainCharacter
        else if Ipv4Addr.endsInNumber asciiDomain then
          match Ipv4Addr.parseWhatwg asciiDomain with
          | .ok addr => .ok (.ipv4 addr)
          | .error e => .error e
        else
          .ok (.domain asciiDomain)

/-- Alias for {name}`Host.parseWhatwg`. -/
abbrev Host.parse := Host.parseWhatwg

/-- Return whether a character is an RFC 3986 §2.2 {lit}`sub-delims` or §2.3 {lit}`unreserved` character. -/
def isRfc3986RegNameChar (c : Char) : Bool :=
  isAsciiAlphanum c ||
  c == '-' || c == '.' || c == '_' || c == '~' ||
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' ||
  c == '*' || c == '+' || c == ',' || c == ';' || c == '='

/-- Validate an RFC 3986 §3.2.2 {lit}`reg-name` ({lit}`*( unreserved / pct-encoded / sub-delims )`). -/
def validateRfc3986RegName (cs : List Char) : Except ParseError Unit :=
  match cs with
  | [] => .ok ()
  | '%' :: h1 :: h2 :: rest =>
    if isAsciiHexDigit h1 && isAsciiHexDigit h2 then
      validateRfc3986RegName rest
    else
      .error .invalidPercentEncoding
  | '%' :: _ => .error .invalidPercentEncoding
  | c :: rest =>
    if isRfc3986RegNameChar c then
      validateRfc3986RegName rest
    else
      .error (.invalidCharacter c)

/-- Return whether {lit}`s` (without brackets) matches RFC 3986 §3.2.2
{lit}`IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )`. -/
def isRfc3986IpvFuture (s : String) : Bool :=
  match s.toList with
  | v :: rest =>
    if v == 'v' || v == 'V' then
      let hexPart := rest.takeWhile isAsciiHexDigit
      let afterHex := rest.dropWhile isAsciiHexDigit
      match afterHex with
      | '.' :: tail =>
        !hexPart.isEmpty && !tail.isEmpty &&
          tail.all (fun c => isRfc3986RegNameChar c || c == ':')
      | _ => false
    else
      false
  | [] => false

/-- Parse a host strictly per RFC 3986 §3.2.2 ({lit}`IP-literal / IPv4address / reg-name`),
including {lit}`IPvFuture` literals preserved verbatim as opaque hosts. -/
def Host.parseRfc3986 (input : String) : Except ParseError Host :=
  match input.toList with
  | '[' :: rest =>
    match rest.reverse with
    | ']' :: innerRev =>
      let inner := String.ofList innerRev.reverse
      if isRfc3986IpvFuture inner then
        .ok (.opaque ("[" ++ inner ++ "]"))
      else
        match Ipv6Addr.parse inner with
        | .ok addr => .ok (.ipv6 addr)
        | .error e => .error e
    | _ => .error .invalidIpv6Address
  | chars =>
    match Ipv4Addr.parseStrict input with
    | .ok addr => .ok (.ipv4 addr)
    | .error _ =>
      match validateRfc3986RegName chars with
      | .ok () => .ok (.domain input)
      | .error e => .error e

end Url
