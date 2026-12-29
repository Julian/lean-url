module

public import Url.RFC3986.Normalize

@[expose] public section

namespace Url.RFC3986

/-!
# RFC 3986 §5.2 Reference Resolution

Strict RFC 3986 §5.2.2 reference resolution (both raw {lit}`resolveUnnormalized`
and §6.2.2/§6.2.3 normalized {lit}`resolveReference`), §5.2.3 path merging, and
string-level {lit}`resolve` and {lit}`join` entry points.
-/

/-- RFC 3986 §5.2.3 {lit}`merge` of a base path and relative reference path. -/
def mergePaths (baseAuth : Option String) (basePath refPath : String) : String :=
  if baseAuth.isSome && basePath.isEmpty then
    "/" ++ refPath
  else
    let revChars := basePath.toList.reverse
    let rec dropUntilSlash : List Char → List Char
      | [] => []
      | '/' :: rest => '/' :: rest
      | _ :: rest => dropUntilSlash rest
    let prefixPath := String.ofList (dropUntilSlash revChars).reverse
    prefixPath ++ refPath

/-- Pure RFC 3986 §5.2.2 strict reference resolution without §6.2 normalization. -/
def resolveUnnormalized (b r : Reference) : Reference :=
  if r.scheme.isSome then
    { scheme := r.scheme
      authority := r.authority
      path := removeDotSegments r.path
      query := r.query
      fragment := r.fragment }
  else
    let (auth, path, query) :=
      if r.authority.isSome then
        (r.authority, removeDotSegments r.path, r.query)
      else if r.path.isEmpty then
        let q := if r.query.isSome then r.query else b.query
        (b.authority, b.path, q)
      else
        let p :=
          if hasPrefix r.path "/" then
            removeDotSegments r.path
          else
            removeDotSegments (mergePaths b.authority b.path r.path)
        (b.authority, p, r.query)
    { scheme := b.scheme
      authority := auth
      path := path
      query := query
      fragment := r.fragment }

/-- RFC 3986 §5.2.2 strict reference resolution with §6.2.2/§6.2.3 normalization on parsed {name}`Reference`s. -/
def resolveReference (b r : Reference) : Reference :=
  normalizeReference (resolveUnnormalized b r)

/-- Resolve a relative or absolute reference string against a base {name}`Reference`. -/
def join (base : Reference) (refStr : String) : Reference :=
  resolveReference base (parse refStr)

/-- RFC 3986 §5.2.2 strict reference resolution with §6.2.2/§6.2.3 normalization on strings:
resolve {lit}`refStr` against {lit}`baseStr`. -/
def resolve (baseStr refStr : String) : String :=
  (resolveReference (parse baseStr) (parse refStr)).format

end Url.RFC3986
