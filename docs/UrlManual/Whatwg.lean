import VersoManual
import Url

open Verso.Genre Manual

set_option verso.docstring.elabMarkdown false

#doc (Manual) "WHATWG URL Standard (import Url)" =>
%%%
tag := "whatwg"
file := "whatwg"
%%%

Importing `Url` exposes the default WHATWG URL Standard implementation: the `Url` record, §4.3
basic URL parser, §4.5 serializer, §4.7 security origins, §3.5 host and IPv4/IPv6 parsers, §5
`application/x-www-form-urlencoded` queries, §1.3 percent-encoding, RFC 3492 Punycode, `Ord`
instances (`Url`, `Url.Host`, `Url.Ipv4Addr`, `Url.Ipv6Addr`, `Url.Origin`), `Url`-level query
and path helpers, and validated immutable setters alongside WHATWG §6.1 DOM-compatible setters.

# URL Record, Parsing, and Resolution
%%%
tag := "whatwg-parsing"
file := "parsing"
%%%

{docstring Url}

{docstring Url.Path}

{docstring Url.ParseError}

{docstring Url.ParseOptions}

{docstring Url.options}

{docstring Url.ParseOptions.withBaseUrl}

{docstring Url.ParseOptions.withDomainToAscii}

{docstring Url.ParseOptions.parse}

{docstring Url.parse}

{docstring Url.parseWithBase}

{docstring Url.parseWithBaseStr}

{docstring Url.join}

{docstring Url.parseWithParams}

{docstring Url.makeRelative}

{docstring Url.format}

# Getters, Validated Setters, and Path/Query Helpers
%%%
tag := "whatwg-accessors"
file := "accessors"
%%%

`Url` provides ergonomic getters matching both Lean conventions (`scheme`, `domain`, `hostStr`,
`pathSegments`, `portOrKnownDefault`, `queryPairs`, `queryGet?`, `queryGetAll`, `password?`) and
WHATWG DOM attribute getters (`href`, `protocol`, `hostname`, `hostAndPort`, `portStr`,
`pathname`, `search`, `hash`).

Mutation helpers come in two flavors: validated setters returning `Except Url.ParseError Url`
(`setScheme`, `setUsername`, `setPassword`, `setHost`, `setHostname`, `setPort`, `setPortStr`,
`pushPathSegment`, `popPathSegment`, `setPathSegments`), and infallible/WHATWG §6.1 DOM setters
(`setProtocol`, `setUsernameWhatwg`, `setPasswordWhatwg`, `setHostWhatwg`, `setHostnameWhatwg`,
`setPortWhatwg`, `setPathname`, `setQuery`, `setSearch`, `setFragment`, `setHash`,
`withoutQuery`, `withoutFragment`, `setQueryPairs`, `appendQueryPair`, `setQueryPair`,
`removeQueryKey`).

{docstring Url.href}

{docstring Url.protocol}

{docstring Url.domain}

{docstring Url.hostStr}

{docstring Url.hostname}

{docstring Url.hostAndPort}

{docstring Url.portStr}

{docstring Url.portOrKnownDefault}

{docstring Url.pathname}

{docstring Url.pathSegments}

{docstring Url.search}

{docstring Url.queryPairs}

{docstring Url.queryGet?}

{docstring Url.queryGetAll}

{docstring Url.hash}

{docstring Url.password?}

{docstring Url.cannotBeABase}

{docstring Url.hasAuthority}

{docstring Url.includesCredentials}

{docstring Url.setScheme}

{docstring Url.setProtocol}

{docstring Url.setUsername}

{docstring Url.setUsernameWhatwg}

{docstring Url.setPassword}

{docstring Url.setPasswordWhatwg}

{docstring Url.setHost}

{docstring Url.setHostWhatwg}

{docstring Url.setHostname}

{docstring Url.setHostnameWhatwg}

{docstring Url.setPort}

{docstring Url.setPortStr}

{docstring Url.setPortWhatwg}

{docstring Url.setPathname}

{docstring Url.pushPathSegment}

{docstring Url.popPathSegment}

{docstring Url.setPathSegments}

{docstring Url.setQuery}

{docstring Url.setSearch}

{docstring Url.setQueryPairs}

{docstring Url.appendQueryPair}

{docstring Url.setQueryPair}

{docstring Url.removeQueryKey}

{docstring Url.setFragment}

{docstring Url.setHash}

{docstring Url.withoutQuery}

{docstring Url.withoutFragment}

# Hosts, IP Addresses, and Security Origins
%%%
tag := "whatwg-hosts-origins"
file := "hosts-origins"
%%%

{docstring Url.Host}

{docstring Url.Host.format}

{docstring Url.Host.parse}

{docstring Url.Host.parseWhatwg}

{docstring Url.Host.parseRfc3986}

{docstring Url.Ipv4Addr}

{docstring Url.Ipv4Addr.parseStrict}

{docstring Url.Ipv4Addr.parseWhatwg}

{docstring Url.Ipv4Addr.format}

{docstring Url.Ipv4Addr.toUInt32}

{docstring Url.Ipv4Addr.ofUInt32}

{docstring Url.Ipv6Addr}

{docstring Url.Ipv6Addr.parse}

{docstring Url.Ipv6Addr.format}

{docstring Url.Ipv6Addr.toArray}

{docstring Url.Ipv6Addr.ofArray?}

{docstring Url.Origin}

{docstring Url.origin}

{docstring Url.Origin.asciiSerialization}

{docstring Url.Origin.isTuple}

{docstring Url.isSpecialScheme}

{docstring Url.defaultPortForScheme}

# Queries, Percent-Encoding, and Punycode
%%%
tag := "whatwg-query-encoding"
file := "query-encoding"
%%%

{docstring Url.Query.parse}

{docstring Url.Query.serialize}

{docstring Url.Query.get?}

{docstring Url.Query.getAll}

{docstring Url.Query.appendPair}

{docstring Url.Query.setPair}

{docstring Url.Query.removeKey}

{docstring Url.EncodeSet}

{docstring Url.percentEncode}

{docstring Url.percentEncodeFragment}

{docstring Url.percentDecode}

{docstring Url.percentDecodeUtf8?}

{docstring Url.percentDecodeLossy}

{docstring Url.normalizePercent}

{docstring Url.Punycode.encode}

{docstring Url.Punycode.decode}

{docstring Url.Punycode.encodeLabel}

{docstring Url.Punycode.decodeLabel}
