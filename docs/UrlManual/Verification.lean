import VersoManual
import Url
import Url.RFC3986

open Verso.Genre Manual

set_option verso.docstring.elabMarkdown false

#doc (Manual) "Formal Verification and Standards Compliance" =>
%%%
tag := "verification"
file := "verification"
%%%

`lean-url` pairs machine-checked kernel proofs (`Url.Proofs`, `Url.RFC3986.Proofs`) with an
exhaustive compile-time audit (`Test/ProofTests.lean`), Lean 4 `module`-mode kernel transparency
checks (`Test/ModuleProofTests.lean`), independent `leanchecker` proof replay, and runtime
conformance testing against upstream W3C Web Platform Tests (WPT), RFC 3986/3987, RFC 3492, and
JSON Schema `referencing-suite` fixtures.

# WHATWG Kernel Proofs (`Url.Proofs`)
%%%
tag := "verification-whatwg-proofs"
file := "whatwg-proofs"
%%%

{docstring Url.Ipv4Addr.ofUInt32_toUInt32}

{docstring Url.Ipv4Addr.toUInt32_ofUInt32}

{docstring Url.Ipv4Addr.parseStrict_format}

{docstring Url.Ipv6Addr.ofArray?_toArray}

{docstring Url.hexDigitVal_hexCharUpper}

{docstring Url.percentDecodeBytes_percentEncodeByte}

{docstring Url.utf8DecodeLossy_utf8EncodeChar}

{docstring Url.toAsciiLower_idempotent}

{docstring Url.defaultPortForScheme_isSpecial}

{docstring Url.Query.get?_removeKey_self}

{docstring Url.Query.getAll_removeKey_self}

{docstring Url.cannotBeABase_iff_pathSegments_none}

{docstring Url.format_excludeFragment_eq}

{docstring Url.WorkingUrl.toUrl_ofUrl}

# RFC 3986 / RFC 3987 Kernel Proofs (`Url.RFC3986.Proofs`)
%%%
tag := "verification-rfc3986-proofs"
file := "rfc3986-proofs"
%%%

{docstring Url.RFC3986.format_parse}

{docstring Url.RFC3986.removeDotSegments_idempotent}

{docstring Url.RFC3986.normalizeReference_idempotent}

{docstring Url.RFC3986.stripFragment_no_hash}

{docstring Url.RFC3986.stripFragment_idempotent}

{docstring Url.RFC3986.normalizeBase_no_hash}

{docstring Url.RFC3986.stripFragment_normalizeBase}

{docstring Url.RFC3986.resolveUnnormalized_with_scheme}

{docstring Url.RFC3986.resolveUnnormalized_empty_ref}

{docstring Url.RFC3986.parseStrict_implies_parseIriReference}

{docstring Url.RFC3986.parseAbsolute_implies_parseIri}

{docstring Url.RFC3986.isValidUri_implies_isValidIri}

{docstring Url.RFC3986.format_ofUrl}

# Whole-Library Audit, `module`-Mode Transparency, and Proof Replay
%%%
tag := "verification-audit"
file := "audit"
%%%

The `ProofTests` library target compiles two verification modules:

* `Test/ProofTests.lean` runs `#guard_msgs` pins on headline theorems and executes an exact
  15-module `envAll.constants.map₁` audit (with `env.setExporting false` so private helpers are
  also inspected) covering all 2,325 declarations across all 15 `Url` / `Url.*` modules plus
  `ProofTests` itself (`envAll.constants.map₂`), verifying every `constNames` and
  `extraConstNames` entry and running `Lean.collectAxioms` on every declaration.
* `Test/ModuleProofTests.lean` compiles under Lean 4's `module` system (`public import Url`,
  `public import Url.RFC3986`) to guarantee that downstream `module`-mode consumers (such as
  `jsonschema.lean`) can reduce core `Url` and `Url.RFC3986` operations directly in the kernel
  via `by decide`.

Together with `-Kwfail=true` and `leanchecker` kernel replay, this guarantees:

* Only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) are used anywhere in
  the library or its proofs.
* Zero custom axioms, zero opaque constants, zero proof holes, zero compiler-trusted reductions,
  zero non-total functions, and zero FFI or external implementation hooks exist in the package.
* Independently of `lake test`, all four exported environments (`Url`, `Url.RFC3986`,
  `ProofTests`, and `ModuleProofTests`) are exported with `lake env leanexport` and
  kernel-replayed in CI via `lake env leanchecker --from-export`.

# Standards Compliance and UTS #46 Deferral
%%%
tag := "verification-compliance"
file := "compliance"
%%%

`lake -Kwfail=true test` compiles `ProofTests` and `ModuleProofTests` and executes 1,651 runtime
conformance and unit assertions with zero failures:

* *WPT WHATWG `urltestdata.json`*: 969 passed, 18 explicitly skipped, 0 failed (987 total).
* *WPT WHATWG `setters_tests.json`*: 278 passed, 6 explicitly skipped, 0 failed (284 total).
* *RFC 3986 / RFC 3987 / `referencing-suite`*: 252 passed, 0 failed (covering RFC 3986 §5.4.1
  normal examples, §5.4.2 abnormal examples, §6.2 normalization, strict RFC 3986 URI and RFC 3987
  IRI validation, JSON Schema `uri`/`uri-reference`/`iri`/`iri-reference` edge cases, and
  `referencing-suite` base-URI resolution).
* *Unit, RFC 3492 §7.1 Punycode, IPv4/IPv6, Origin, JSON, and Bridge Suite*: 152 passed, 0 failed
  (including all 19 official RFC 3492 §7.1 Punycode encode/decode vectors).

*Explicit UTS #46 IDNA deferral*: Ideographic label separators (`U+3002`) and Unicode
noncharacters are handled natively. The remaining 24 skipped WPT cases (18 in `urltestdata.json`
and 6 in `setters_tests.json`) are strictly limited to special-scheme hosts relying on full
Unicode UTS #46 non-ASCII domain mapping tables, which can be supplied externally via
`Url.ParseOptions.withDomainToAscii`:

* UTS #46 ignored code points (`U+00AD`, `U+200B`, `U+2060`, `U+FEFF`): 8 parser + 6 setter cases.
* UTS #46 fullwidth ASCII NFKC mapping (`U+FF01..U+FF5E`): 8 parser cases.
* UTS #46 non-ASCII whitespace mapping (`U+00A0`, `U+3000`): 1 parser case.
* UTS #46 mathematical alphanumeric NFKC mapping (`U+1D400..U+1D7FF`): 1 parser case.

All ASCII domains, Punycode (`xn--`) ACE labels, non-ASCII Unicode labels without UTS #46 NFKC
remapping, IPv4/IPv6 literals, opaque hosts, paths, queries, fragments, origins, and setters are
implemented in full.
