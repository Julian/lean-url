module

public import Url.Error
public import Url.Percent
public import Url.IpAddr
public import Url.Punycode
public import Url.Host
public import Url.Origin
public import Url.Query
public import Url.Basic
public import Url.Proofs

@[expose] public section

/-!
# {lit}`url` ({lit}`lean-url`)

Pure, total, formally verified URL parsing, serialization, resolution, and
manipulation for Lean 4 implementing the WHATWG URL Standard
({lit}`https://url.spec.whatwg.org/`).

Importing {lit}`Url` exposes the WHATWG {name}`Url` type ({name}`Url.parse`,
{name}`Url.join`, {name}`Url.makeRelative`, {name}`Url.Host`, {name}`Url.Origin`,
{module}`Url.Query`, {module}`Url.Punycode`, and {name}`Url.Ipv4Addr` / {name}`Url.Ipv6Addr`).
For RFC 3986 URI / RFC 3987 IRI syntax validation, normalization, and reference
resolution, import {lit}`Url.RFC3986` explicitly as an opt-in module.

## Modules

* {module}`Url.Error` — {name}`Url.ParseError` diagnostics for WHATWG, RFC 3986/3987, IP, and Punycode parsing.
* {module}`Url.Percent` — WHATWG §1.3 percent-encode sets, UTF-8 percent-encoding/decoding, and RFC 3986 §6.2.2.2 normalization.
* {module}`Url.IpAddr` — strict RFC 3986 and WHATWG §3.5 IPv4/IPv6 parsing and canonical RFC 5952 formatting.
* {module}`Url.Punycode` — pure, total RFC 3492 Bootstring / Punycode encoder, decoder, and ACE ({lit}`xn--`) label helpers.
* {module}`Url.Host` — {name}`Url.Host` representation, formatting, and WHATWG / RFC 3986 host parsing.
* {module}`Url.Origin` — WHATWG §4.7 security {name}`Url.Origin` representation, special schemes, and HTML §7.5 serialization.
* {module}`Url.Query` — WHATWG §5 {lit}`application/x-www-form-urlencoded` query parsing, serialization, and pair manipulation.
* {module}`Url.Basic` — WHATWG §4.3 basic URL parser, serializer, setters, {name}`Url.makeRelative`, {name}`Url.parseWithParams`, and JSON codecs.
* {module}`Url.Proofs` — machine-checked formal invariants for IPv4/IPv6, percent-encoding, origins, queries, and {name}`Url` operations.
-/
