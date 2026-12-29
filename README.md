# lean-url

Pure, total, formally verified URL parsing, serialization, resolution, and manipulation for Lean 4.

Importing `Url` provides the [WHATWG URL Standard](https://url.spec.whatwg.org/) API by default.
Strict RFC 3986 URI and RFC 3987 IRI validation, normalization, and reference resolution are
available via an explicit opt-in `import Url.RFC3986`.

## Installation

Add `url` to your `lakefile.lean`:

```lean
require url from git
  "https://github.com/Julian/lean-url" @ "v2026.12.0"
```

Or `lakefile.toml`:

```toml
[[require]]
name = "url"
git = "https://github.com/Julian/lean-url"
rev = "v2026.12.0"
```

Pure Lean 4 with zero external dependencies and zero C/FFI code.

## Quickstart

### WHATWG URL Standard (`import Url`)

```lean
import Url

def exampleWhatwg : IO Unit := do
  match Url.parse "HTTPS://ExAmPlE.COM:443/api/v1/items/../orders?sort=asc#top" with
  | .ok base =>
    IO.println s!"href   = {base.href}"
    IO.println s!"domain = {repr base.domain}"
    IO.println s!"origin = {base.origin.asciiSerialization}"
    match base.join "../users/42?active=true" with
    | .ok target =>
      IO.println s!"joined = {target.href}"
      IO.println s!"rel    = {repr (Url.makeRelative base target)}"
    | .error err =>
      IO.eprintln s!"join failed: {err}"
  | .error err =>
    IO.eprintln s!"parse failed: {err}"

  match Url.parseWithParams "https://example.com/search" [("q", "lean 4"), ("lang", "en")] with
  | .ok u =>
    match u.setPort (some 8443) with
    | .ok u' => IO.println s!"search = {u'.href}"
    | .error err => IO.eprintln s!"setPort failed: {err}"
  | .error err =>
    IO.eprintln s!"parseWithParams failed: {err}"
```

`Url` also provides `Url.domain`, `Url.Host.parse`, `Ord` instances (`Url`, `Url.Host`,
`Url.Ipv4Addr`, `Url.Ipv6Addr`, `Url.Origin`, and `Url.RFC3986.Reference`), `Url`-level query and
path helpers (`queryGet?`, `queryGetAll`, `appendQueryPair`, `setQueryPair`, `removeQueryKey`,
`pushPathSegment`, `popPathSegment`, `setPathSegments`), and `Url.ParseOptions.withDomainToAscii`
for plugging in an external UTS #46 / IDNA processor.

### RFC 3986 URI & RFC 3987 IRI (`import Url.RFC3986`)

```lean
import Url.RFC3986

def exampleRfc3986 : IO Unit := do
  let resolved := Url.RFC3986.resolve
    "https://example.com/schemas/v1/order.json"
    "../common/address.json#/$defs/zip"
  let base := Url.RFC3986.normalizeBase resolved
  IO.println s!"resolved  = {resolved}"
  IO.println s!"base      = {base}"
  IO.println s!"valid URI = {Url.RFC3986.isValidUri resolved}"
  IO.println s!"valid IRI = {Url.RFC3986.isValidIri "https://bücher.example/über?q=1"}"
```

Explicit conversion bridges connect both surfaces: `u.toRfc3986` / `Url.RFC3986.Reference.ofUrl`
(proved format-preserving by `Url.RFC3986.format_ofUrl`), `Reference.toUrl`, `Reference.toUrl?`,
and `Reference.toUrlWithBase`.

## Standards Compliance & Verification

`lake -Kwfail=true test` compiles `ProofTests` and `ModuleProofTests` (compile-time kernel
reductions, `#guard_msgs` axiom pins, Lean 4 `module`-mode transparency checks, and the
exhaustive 15-module `Lean.collectAxioms` audit) and executes **1,651** runtime conformance and
unit checks with **0 failures** (**24** UTS #46 cases explicitly skipped):

- **WHATWG URL Standard (WPT `urltestdata.json`)**: 969 passed, 18 skipped, 0 failed (987 total).
- **WHATWG URL Standard (WPT `setters_tests.json`)**: 278 passed, 6 skipped, 0 failed (284 total).
- **RFC 3986 / RFC 3987 / `referencing-suite`**: 252 passed, 0 failed (RFC 3986 §5.4.1 normal &
  §5.4.2 abnormal resolution, §6.2 normalization, strict URI / URI-reference and IRI /
  IRI-reference validators, JSON Schema format edge cases, and `referencing-suite` resolution).
- **Unit, RFC 3492 §7.1 Punycode, IPv4/IPv6, Origin, JSON & Bridge Suite**: 152 passed, 0 failed
  (including all 19 RFC 3492 §7.1 Punycode encode/decode vectors).

Independently of `lake test`, CI exports all four compiled library environments (`Url`,
`Url.RFC3986`, `ProofTests`, and `ModuleProofTests`) via `lake env leanexport` and replays them
through the standalone `leanchecker` kernel verifier, while `Test/ProofTests.lean` audits every
declaration across all 15 library modules for standard axioms only and zero `opaque`/`partial`,
`unsafe`, `@[extern]`, or `@[implemented_by]`.

### Explicit UTS #46 IDNA Deferral

`Url.Host.parse` (`Url.Host.parseWhatwg`) implements ASCII lowercasing, ideographic label
separator (`U+3002`) handling, Unicode noncharacter rejection, and pure RFC 3492 Punycode
(`Url.Punycode`) encoding, decoding, and `xn--` ACE validation. Full Unicode UTS #46 non-ASCII
domain mapping tables (NFKC fullwidth/mathematical mapping, ignored format characters, and
non-ASCII whitespace mapping) are intentionally deferred to external IDNA support via
`Url.ParseOptions.withDomainToAscii` rather than shipping large Unicode data tables in the core
URL package. All 24 skipped WPT cases (18 in `urltestdata.json`, 6 in `setters_tests.json`) fall
strictly into these UTS #46 non-ASCII domain mapping categories.

## Development & Verification

```bash
# Strict build (warningAsError) and test suite (including ProofTests & ModuleProofTests)
lake -R -Kwfail=true build Url ProofTests url-test url-bench
lake -Kwfail=true test

# Independent kernel proof replay via leanexport + leanchecker
tmpdir="$(mktemp -d)"
lake env leanexport Url > "$tmpdir/url.ndjson"
lake env leanchecker --from-export "$tmpdir/url.ndjson"
lake env leanexport Url.RFC3986 > "$tmpdir/url-rfc3986.ndjson"
lake env leanchecker --from-export "$tmpdir/url-rfc3986.ndjson"
lake env leanexport ProofTests > "$tmpdir/prooftests.ndjson"
lake env leanchecker --from-export "$tmpdir/prooftests.ndjson"
lake env leanexport ModuleProofTests > "$tmpdir/module-prooftests.ndjson"
lake env leanchecker --from-export "$tmpdir/module-prooftests.ndjson"
rm -rf "$tmpdir"

# Pre-commit hooks, workflow security audit, and Actions lockfile check
prek run --all-files
zizmor --no-progress --pedantic --strict-collection .
gh actions-lock --verify
```

### Documentation (Verso)

All library docstrings in `Url/*.lean` and `Url/RFC3986/*.lean` are compiled with Lean's built-in
Verso checker (`doc.verso = true`, `doc.verso.module = true`, zero external dependencies for
downstream users).

A standalone nested Verso manual package lives in `docs/` (`docs/lakefile.toml`) and is published
to GitHub Pages via `.github/workflows/docs.yml`. To build and preview it locally:

```bash
lake -d docs build url-manual
lake -d docs exe url-manual --output docs/_out
python3 -m http.server -d docs/_out/html-multi 8000
```

### Self-benchmarking & profiling with Melpomene

`lean-url` includes `Bench/Main.lean` (`url-bench`) and `melpomene.toml` so its hot paths
(`whatwg-parse`, `whatwg-parse-long`, `whatwg-join`, `rfc3986-resolve`, `rfc3986-normalize`,
`percent-decode`) can be profiled and benchmarked standalone with
[Melpomene](https://github.com/Julian/Melpomene):

```bash
.lake/build/bin/url-bench whatwg-parse 5000
.lake/build/bin/url-bench whatwg-parse-long 2000
mel diagnose --bench whatwg-parse
mel diagnose --bench whatwg-parse-long --scale
mel probe --bench rfc3986-resolve --reps 2
mel compare --bench whatwg-parse --blocks 16
```
