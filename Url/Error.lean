module

@[expose] public section

namespace Url

/-!
# URL Parse Errors

Error types for WHATWG URL Standard, RFC 3986 URI, RFC 3987 IRI, IP address,
and RFC 3492 Punycode parsing and mutation operations.
-/

/-- Errors produced when parsing or mutating URLs, hosts, IP addresses, or Punycode labels. -/
inductive ParseError where
  /-- An empty host was supplied where a non-empty host is required. -/
  | emptyHost
  /-- Internationalized domain name (IDNA / Punycode) processing failed. -/
  | idnaError
  /-- The port number is malformed or exceeds 65535. -/
  | invalidPort
  /-- The IPv4 address syntax or range is invalid. -/
  | invalidIpv4Address
  /-- The IPv6 address syntax is invalid. -/
  | invalidIpv6Address
  /-- A forbidden host or domain character was encountered. -/
  | invalidDomainCharacter
  /-- The URL scheme is empty or contains invalid characters. -/
  | invalidScheme
  /-- A percent-encoding escape sequence is incomplete or uses non-hex digits. -/
  | invalidPercentEncoding
  /-- An unexpected character was encountered in a strict RFC 3986/3987 component. -/
  | invalidCharacter (c : Char)
  /-- A relative URL reference was parsed without a base URL. -/
  | relativeUrlWithoutBase
  /-- A relative URL reference was resolved against a cannot-be-a-base URL. -/
  | relativeUrlWithCannotBeABaseBase
  /-- Attempted to set a host on a cannot-be-a-base URL. -/
  | setHostOnCannotBeABaseUrl
  /-- Changing the URL scheme is not permitted for the target URL. -/
  | setSchemeFailed
  /-- A non-relative URL is missing a scheme. -/
  | missingSchemeNonRelativeUrl
  /-- A special URL requires a host, but none was provided. -/
  | hostMissing
  /-- The authority component is syntactically invalid. -/
  | invalidAuthority
  /-- Numeric overflow occurred while decoding a value. -/
  | overflow
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

/-- Human-readable description of a URL parse error. -/
def ParseError.description : ParseError → String
  | .emptyHost => "empty host"
  | .idnaError => "invalid international domain name"
  | .invalidPort => "invalid port number"
  | .invalidIpv4Address => "invalid IPv4 address"
  | .invalidIpv6Address => "invalid IPv6 address"
  | .invalidDomainCharacter => "invalid domain character"
  | .invalidScheme => "invalid scheme"
  | .invalidPercentEncoding => "invalid percent-encoding"
  | .invalidCharacter c => s!"invalid character '{c}'"
  | .relativeUrlWithoutBase => "relative URL without a base"
  | .relativeUrlWithCannotBeABaseBase => "relative URL with a cannot-be-a-base base"
  | .setHostOnCannotBeABaseUrl => "cannot set host on a cannot-be-a-base URL"
  | .setSchemeFailed => "cannot set scheme"
  | .missingSchemeNonRelativeUrl => "missing scheme on non-relative URL"
  | .hostMissing => "host is missing"
  | .invalidAuthority => "invalid authority"
  | .overflow => "numeric overflow"

instance : ToString ParseError := ⟨ParseError.description⟩

end Url
