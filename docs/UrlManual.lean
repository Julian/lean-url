import VersoManual
import Url
import Url.RFC3986
import UrlManual.Whatwg
import UrlManual.Rfc3986
import UrlManual.Verification

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "url: Pure, Formally Verified URL Parsing for Lean 4" =>
%%%
shortTitle := "url"
authors := ["Julian Berman"]
tag := "top"
%%%

`url` (`Julian/lean-url`) is a pure, total, zero-dependency Lean 4 library implementing the
[WHATWG URL Standard](https://url.spec.whatwg.org/) as its default surface (`import Url`),
together with an explicit opt-in RFC 3986 URI / RFC 3987 IRI suite (`import Url.RFC3986`).

Every parser, serializer, resolver, normalizer, and mutator is written in pure total Lean 4 with
no FFI or external C code, so the same definitions run natively at runtime and reduce directly in
the Lean kernel.

# Installation
%%%
tag := "installation"
file := "installation"
%%%

Add `url` to your `lakefile.lean`:

```
require url from git
  "https://github.com/Julian/lean-url" @ "v2026.12.0"
```

Or to `lakefile.toml`:

```
[[require]]
name = "url"
git = "https://github.com/Julian/lean-url"
rev = "v2026.12.0"
```

# Quickstart
%%%
tag := "quickstart"
file := "quickstart"
%%%

## Default WHATWG URL Standard (`import Url`)

Import `Url` to parse, inspect, resolve, and mutate URLs according to the WHATWG URL Standard.
Every snippet below is type-checked directly against `Url` and `Url.RFC3986` when building this
manual.

```lean
def inspectWhatwg :
    Except Url.ParseError
      (String × String × Option String) := do
  let base ← Url.parse
    "HTTPS://ExAmPlE.COM:443/a/b/../c?sort=asc#top"
  let target ← base.join "../users/42?active=true"
  let rel := Url.makeRelative base target
  pure (target.href, target.origin.asciiSerialization, rel)

def buildSearchUrl : Except Url.ParseError String := do
  let u ← Url.parseWithParams "https://example.com/search"
    [("q", "lean 4"), ("lang", "en")]
  let u ← u.setPort (some 8443)
  pure u.href
```

## Explicit Opt-In RFC 3986 / RFC 3987 (`import Url.RFC3986`)

Import `Url.RFC3986` explicitly when you need strict RFC 3986 URI / URI-reference or RFC 3987 IRI
validation, §5.2 reference resolution, or §6.2 normalization (for example, JSON Schema `$id`/`$ref`
resolution or `format` validation).

```lean
def resolveAndValidate : String × Bool × Bool :=
  let resolved := Url.RFC3986.resolve
    "https://example.com/schemas/v1/order.json"
    "../common/address.json#/$defs/zip"
  let validUri := Url.RFC3986.isValidUri resolved
  let validIri := Url.RFC3986.isValidIri
    "https://bücher.example/über?q=1"
  (resolved, validUri, validIri)

def bridgeExample (u : Url) : Except Url.ParseError Url :=
  let ref : Url.RFC3986.Reference := u.toRfc3986
  ref.toUrl
```

# Scope and Design Notes
%%%
tag := "design-notes"
file := "design-notes"
%%%

* *Default WHATWG surface vs. opt-in RFC 3986/3987*: `import Url` imports the WHATWG modules
  (`Url.Error`, `Url.Percent`, `Url.IpAddr`, `Url.Punycode`, `Url.Host`, `Url.Origin`,
  `Url.Query`, `Url.Basic`, and `Url.Proofs`), exposing the root type `Url` together with
  types and sub-namespaces `Url.Host`, `Url.Origin`, `Url.Ipv4Addr`, `Url.Ipv6Addr`, `Url.Query`,
  and `Url.Punycode`. Declarations defined in modules `Url.Percent` and `Url.Proofs` live directly
  in `namespace Url` (for example, `Url.percentEncode`, `Url.percentDecode`,
  `Url.Ipv4Addr.ofUInt32_toUInt32`). RFC 3986/3987 parsing, validation, normalization, and
  resolution live under `Url.RFC3986` and are imported explicitly when needed.
* *Pure, total, kernel-reducible Lean 4*: All algorithms are total and depend solely on Lean's
  standard library. Core operations reduce directly inside `by decide` proofs (including under
  Lean 4's `module` system) and are independently replayed by `leanchecker`.
* *UTS #46 IDNA scope*: `Url.Host.parse` (`Url.Host.parseWhatwg`) performs ASCII lowercasing,
  ideographic label separator (`U+3002`) handling, Unicode noncharacter rejection, and full RFC
  3492 Punycode (`Url.Punycode`) encoding, decoding, and ACE (`xn--`) validation. Full Unicode
  UTS #46 non-ASCII domain mapping tables (NFKC fullwidth/mathematical mapping, ignored format
  characters, and non-ASCII whitespace mapping) are intentionally deferred to external IDNA
  support, which can be plugged in via `Url.ParseOptions.withDomainToAscii`.

{include 1 UrlManual.Whatwg}

{include 1 UrlManual.Rfc3986}

{include 1 UrlManual.Verification}
