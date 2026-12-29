import VersoManual
import Url.RFC3986

open Verso.Genre Manual

set_option verso.docstring.elabMarkdown false

#doc (Manual) "RFC 3986 URI and RFC 3987 IRI Suite (import Url.RFC3986)" =>
%%%
tag := "rfc3986"
file := "rfc3986"
%%%

`Url.RFC3986` is an explicit opt-in module for specifications and protocols that require strict
RFC 3986 URI / URI-reference or RFC 3987 IRI / IRI-reference grammar validation, §5.2 reference
resolution, or §6.2 syntax- and scheme-based normalization rather than WHATWG browser URL parsing.

# References, Authorities, and Decomposition
%%%
tag := "rfc3986-references"
file := "references"
%%%

{docstring Url.RFC3986.Reference}

{docstring Url.RFC3986.Authority}

{docstring Url.RFC3986.parse}

{docstring Url.RFC3986.Reference.format}

{docstring Url.RFC3986.Authority.parseStrict}

{docstring Url.RFC3986.Reference.parseAuthority?}

{docstring Url.RFC3986.splitFragment}

{docstring Url.RFC3986.stripFragment}

{docstring Url.RFC3986.isPlainNameFragment}

{docstring Url.RFC3986.isAbsolute}

# Strict RFC 3986 and RFC 3987 Validators
%%%
tag := "rfc3986-validators"
file := "validators"
%%%

The strict parsers verify RFC 3986 §3–§4 and RFC 3987 §2.2 ABNF rules, including scheme syntax,
IPv4/IPv6/IPvFuture literals, port digits, percent-escape hex digits, `path-noscheme` colon rules,
`ucschar` ranges, and `iprivate` allowance restricted to IRI queries.

{docstring Url.RFC3986.parseStrict}

{docstring Url.RFC3986.parseAbsolute}

{docstring Url.RFC3986.parseIriReference}

{docstring Url.RFC3986.parseIri}

{docstring Url.RFC3986.isValidReference}

{docstring Url.RFC3986.isValidUri}

{docstring Url.RFC3986.isValidIriReference}

{docstring Url.RFC3986.isValidIri}

# Reference Resolution (§5.2) and Normalization (§6.2)
%%%
tag := "rfc3986-resolve-normalize"
file := "resolve-normalize"
%%%

{docstring Url.RFC3986.removeDotSegments}

{docstring Url.RFC3986.normalizeReference}

{docstring Url.RFC3986.normalize}

{docstring Url.RFC3986.normalizeBase}

{docstring Url.RFC3986.mergePaths}

{docstring Url.RFC3986.resolveUnnormalized}

{docstring Url.RFC3986.resolveReference}

{docstring Url.RFC3986.join}

{docstring Url.RFC3986.resolve}

# Bridges with WHATWG `Url`
%%%
tag := "rfc3986-bridges"
file := "bridges"
%%%

`Url.RFC3986` provides explicit bidirectional conversions between `Url` and
`Url.RFC3986.Reference`. Converting a WHATWG `Url` via `Reference.ofUrl` (or `Url.toRfc3986`)
is proved to preserve `Url.format` verbatim (`Url.RFC3986.format_ofUrl`).

{docstring Url.RFC3986.Reference.ofUrl}

{docstring Url.RFC3986.Reference.toUrl}

{docstring Url.RFC3986.Reference.toUrl?}

{docstring Url.RFC3986.Reference.toUrlWithBase}

{docstring Url.toRfc3986}
