import Url
import Url.RFC3986

/-!
# {lit}`url` Self-Benchmark Driver ({lit}`url-bench`)

Deterministic workloads over {lit}`lean-url`'s core hot paths for benchmarking and profiling
with Melpomene ({lit}`mel diagnose`, {lit}`mel diagnose --scale`, {lit}`mel probe`, {lit}`mel compare`):

* {lit}`whatwg-parse <n>` — {name}`Url.parse` + {name}`Url.format` over {lit}`n` realistic WHATWG URLs.
* {lit}`whatwg-parse-long <n>` — {name}`Url.parse` + {name}`Url.format` on a single long URL whose path and query length scales linearly with {lit}`n`.
* {lit}`whatwg-join <n>` — {name}`Url.join` relative resolution against pre-parsed WHATWG base URLs.
* {lit}`rfc3986-resolve <n>` — {name}`Url.RFC3986.resolve` strict RFC 3986 §5.2 resolution + §6.2 normalization.
* {lit}`rfc3986-normalize <n>` — {name}`Url.RFC3986.normalize` syntax- and scheme-based normalization.
* {lit}`percent-decode <n>` — {name}`Url.percentDecode` UTF-8 percent-decoding over ASCII and multi-byte strings.
-/

private def benchWhatwgParse (n : Nat) : IO UInt32 := do
  let inputs : Array String := #[
    "HTTPS://ExAmPlE.COM:443/api/v1/users/../orders/42?expand=items&limit=25#summary",
    "https://alice:s3cr3t@api.example.org:8443/v2/search?q=lean+4&lang=en#top",
    "http://[2001:0db8:0000:0000::1]:8080/status/health?verbose=1",
    "https://bücher.example/über/straße?q=café#sec-1",
    "http://0x7f.0.0.1:80/local/./path/../index.html",
    "ws://realtime.example.net:80/v1/stream?token=abc%20def",
    "file:///var/src/lean-url/Url/Basic.lean",
    "mailto:maintainers@example.org?subject=lean-url"
  ]
  let mut totalBytes : Nat := 0
  for i in [0:n] do
    let s := inputs[i % inputs.size]!
    match Url.parse s with
    | .ok u =>
      totalBytes := totalBytes + u.format.utf8ByteSize
    | .error e =>
      IO.eprintln s!"error: whatwg-parse failed on '{s}': {e}"
      return 1
  IO.println s!"whatwg-parse n={n} bytes={totalBytes}"
  return 0

private def buildLongUrl (n : Nat) : String := Id.run do
  let pathCount := n / 2
  let queryCount := n - pathCount
  let mut s := "HTTPS://ExAmPlE.COM:443"
  for i in [0:pathCount] do
    if i % 8 == 7 then
      s := s ++ "/tmp/.."
    else
      s := s ++ "/seg" ++ toString (i % 97)
  if queryCount > 0 then
    s := s ++ "?"
    for i in [0:queryCount] do
      if i > 0 then
        s := s ++ "&"
      s := s ++ "k" ++ toString (i % 97) ++ "=val%20" ++ toString (i % 31)
  return s ++ "#section-end"

private def benchWhatwgParseLong (n : Nat) : IO UInt32 := do
  let input := buildLongUrl n
  match Url.parse input with
  | .ok u =>
    let totalBytes := u.format.utf8ByteSize
    IO.println s!"whatwg-parse-long n={n} bytes={totalBytes}"
    return 0
  | .error e =>
    IO.eprintln s!"error: whatwg-parse-long failed (n={n}): {e}"
    return 1

private def benchWhatwgJoin (n : Nat) : IO UInt32 := do
  let baseStrs : Array String := #[
    "https://example.com/api/v1/resources/index.json?version=1",
    "https://schemas.example.org/draft/2020-12/meta/core",
    "http://[2001:db8::1]:8080/a/b/c/d?k=v#old",
    "file:///var/data/schemas/root.json"
  ]
  let mut bases : Array Url := #[]
  for s in baseStrs do
    match Url.parse s with
    | .ok u => bases := bases.push u
    | .error e =>
      IO.eprintln s!"error: whatwg-join base parse failed on '{s}': {e}"
      return 1
  let refs : Array String := #[
    "../common/types.json#/$defs/address",
    "./sub/../leaf?limit=50&offset=0#row-10",
    "//cdn.example.net/static/bundle.min.js",
    "?page=2&sort=desc",
    "#/$defs/nonNegativeInteger",
    "https://other.example.com:443/absolute/path"
  ]
  let mut totalBytes : Nat := 0
  for i in [0:n] do
    let b := bases[i % bases.size]!
    let r := refs[i % refs.size]!
    match b.join r with
    | .ok u =>
      totalBytes := totalBytes + u.format.utf8ByteSize
    | .error e =>
      IO.eprintln s!"error: whatwg-join failed on base='{b.format}' ref='{r}': {e}"
      return 1
  IO.println s!"whatwg-join n={n} bytes={totalBytes}"
  return 0

private def benchRfc3986Resolve (n : Nat) : IO UInt32 := do
  let cases : Array (String × String) := #[
    ("http://a/b/c/d;p?q", "../g"),
    ("http://a/b/c/d;p?q", "../../../../g"),
    ("https://example.com/schemas/v1/order.json", "../common/address.json#/$defs/zip"),
    ("https://json-schema.org/draft/2020-12/schema", "#/$defs/anchor"),
    ("HTTPS://ExAmPlE.COM:443/a/b/c?x=1", "./d/../e?y=2#frag"),
    ("http://[2001:DB8::1]:80/base/dir/doc", "//other.example:80/x/../y/%7euser")
  ]
  let mut totalBytes : Nat := 0
  for i in [0:n] do
    let (base, ref) := cases[i % cases.size]!
    let resolved := Url.RFC3986.resolve base ref
    totalBytes := totalBytes + resolved.utf8ByteSize
  IO.println s!"rfc3986-resolve n={n} bytes={totalBytes}"
  return 0

private def benchRfc3986Normalize (n : Nat) : IO UInt32 := do
  let inputs : Array String := #[
    "HTTP://ExAmPlE.CoM:80/a/b/../%7euser/%c3%a9?k=%61#frag",
    "HTTPS://API.EXAMPLE.ORG:443/v1/./items/sub/../../list?filter=a%20b",
    "http://[2001:0DB8::1]:80/foo/bar/../../../baz",
    "WS://Socket.Example.Net:80/stream/%41%42%43/%2f?x=1",
    "https://example.com:/a/./b/../c/%7Ehome#/$defs/item",
    "urn:example:animal:ferret:nose"
  ]
  let mut totalBytes : Nat := 0
  for i in [0:n] do
    let s := inputs[i % inputs.size]!
    let norm := Url.RFC3986.normalize s
    totalBytes := totalBytes + norm.utf8ByteSize
  IO.println s!"rfc3986-normalize n={n} bytes={totalBytes}"
  return 0

private def benchPercentDecode (n : Nat) : IO UInt32 := do
  let inputs : Array String := #[
    "/api/v1/users/Jos%C3%A9%20Garc%C3%ADa/profile",
    "filter=name%3D%22a%2Bb%22&lang=%E6%97%A5%E6%9C%AC%E8%AA%9E&page=1",
    "/docs/%7Euser/2026%2F12%2Frelease%20notes%20%28final%29.md",
    "plain-ascii-segment-without-any-percent-escapes-at-all",
    "%F0%9F%9A%80%20lean-url%20%E2%9C%93%20%C3%BC%C3%B6%C3%A4"
  ]
  let mut totalBytes : Nat := 0
  for i in [0:n] do
    let s := inputs[i % inputs.size]!
    let decoded := Url.percentDecode s
    totalBytes := totalBytes + decoded.utf8ByteSize
  IO.println s!"percent-decode n={n} bytes={totalBytes}"
  return 0

/-- CLI entry point for the {lit}`url-bench` benchmark driver. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["whatwg-parse", nStr] =>
    match nStr.toNat? with
    | some n => benchWhatwgParse n
    | none   => IO.eprintln s!"error: invalid size '{nStr}'"; return 1
  | ["whatwg-parse-long", nStr] =>
    match nStr.toNat? with
    | some n => benchWhatwgParseLong n
    | none   => IO.eprintln s!"error: invalid size '{nStr}'"; return 1
  | ["whatwg-join", nStr] =>
    match nStr.toNat? with
    | some n => benchWhatwgJoin n
    | none   => IO.eprintln s!"error: invalid size '{nStr}'"; return 1
  | ["rfc3986-resolve", nStr] =>
    match nStr.toNat? with
    | some n => benchRfc3986Resolve n
    | none   => IO.eprintln s!"error: invalid size '{nStr}'"; return 1
  | ["rfc3986-normalize", nStr] =>
    match nStr.toNat? with
    | some n => benchRfc3986Normalize n
    | none   => IO.eprintln s!"error: invalid size '{nStr}'"; return 1
  | ["percent-decode", nStr] =>
    match nStr.toNat? with
    | some n => benchPercentDecode n
    | none   => IO.eprintln s!"error: invalid size '{nStr}'"; return 1
  | _ =>
    IO.eprintln "usage: url-bench <whatwg-parse|whatwg-parse-long|whatwg-join|rfc3986-resolve|rfc3986-normalize|percent-decode> <n>"
    return 1
