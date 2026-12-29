module

public import Url.Basic
public import Url.RFC3986.Basic
public import Url.RFC3986.Normalize
public import Url.RFC3986.Resolve
public import Url.RFC3986.Proofs

@[expose] public section

/-!
# {lit}`Url.RFC3986` — Explicit Opt-In RFC 3986 URI & RFC 3987 IRI Suite

Explicit opt-in module providing RFC 3986 URI / URI-reference and RFC 3987
IRI / IRI-reference decomposition, strict syntax validation, §6.2 normalization,
§5.2 reference resolution, formal proofs, and bidirectional conversion bridges
between WHATWG {name}`Url` and {name}`Url.RFC3986.Reference`.

## Modules

* {module}`Url.RFC3986.Basic` — {name}`Url.RFC3986.Reference`, {name}`Url.RFC3986.Authority`, fast kernel-reducible parsing/formatting, and strict RFC 3986 / RFC 3987 validators.
* {module}`Url.RFC3986.Normalize` — linear-time §5.2.4 {name}`Url.RFC3986.removeDotSegments` and §6.2.2–§6.2.3 normalization.
* {module}`Url.RFC3986.Resolve` — §5.2.2 strict reference resolution ({name}`Url.RFC3986.resolveUnnormalized`, {name}`Url.RFC3986.resolveReference`, {name}`Url.RFC3986.resolve`, {name}`Url.RFC3986.join`).
* {module}`Url.RFC3986.Proofs` — formal round-trip, hash-freedom, resolution, and RFC 3986 → RFC 3987 monotonicity proofs.
-/

namespace Url.RFC3986

/-- Convert an RFC 3986 {name}`Reference` into a WHATWG {name}`Url` by parsing its RFC 3986 §5.3
serialization with {name}`Url.parse`. -/
def Reference.toUrl (r : Reference) : Except ParseError Url :=
  Url.parse r.format

/-- Convert an RFC 3986 {name}`Reference` into an {lit}`Option` {name}`Url`, discarding any parse error. -/
def Reference.toUrl? (r : Reference) : Option Url :=
  r.toUrl.toOption

/-- Resolve an RFC 3986 {name}`Reference` against a WHATWG base {name}`Url` using {name}`Url.parseWithBase`. -/
def Reference.toUrlWithBase (base : Url) (r : Reference) : Except ParseError Url :=
  Url.parseWithBase base r.format

/-- Decompose a WHATWG {name}`Url` into an RFC 3986 {name}`Reference` via {name}`Url.RFC3986.parse`. -/
def Reference.ofUrl (u : Url) : Reference :=
  Url.RFC3986.parse u.format

/-- Converting a WHATWG {name}`Url` to a {name}`Reference` and formatting it back reproduces
the exact WHATWG serialization {name}`Url.format`. -/
theorem format_ofUrl (u : Url) : (Reference.ofUrl u).format = u.format :=
  format_parse u.format

end Url.RFC3986

/-- Convert a WHATWG {name}`Url` into an RFC 3986 {name}`Url.RFC3986.Reference`. -/
def Url.toRfc3986 (u : Url) : Url.RFC3986.Reference :=
  Url.RFC3986.Reference.ofUrl u
