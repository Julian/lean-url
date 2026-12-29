module

public import Url
public import Url.RFC3986

@[expose] public section

namespace ModuleProofTests

/-!
# Downstream {lit}`module`-Mode Kernel Transparency Tests

Compiled under Lean 4's {lit}`module` system ({lit}`lake -Kwfail=true build ProofTests`)
and independently replayed by {lit}`leanexport` + {lit}`leanchecker` to verify that
downstream {lit}`module`-mode consumers (such as {lit}`jsonschema.lean`) can reduce
all core {module}`Url` and {module}`Url.RFC3986` operations directly in the kernel
via {lit}`by decide`.
-/

/-- Kernel reduction in {lit}`module` mode for {name}`Url.parse`, {name}`Url.domain`, and {name}`Url.origin`. -/
theorem mod_parse_domain_origin :
    (match Url.parse "HTTPS://ExAmPlE.COM:443/a/b/../c?k=v#sec" with
     | .ok u => some (u.href, u.domain, u.origin.asciiSerialization, u.port)
     | .error _ => none) =
      some ("https://example.com/a/c?k=v#sec", some "example.com", "https://example.com", none) := by
  decide

/-- Kernel reduction in {lit}`module` mode for {name}`Url.join` and {name}`Url.makeRelative`. -/
theorem mod_join_and_makeRelative :
    (match Url.parse "https://example.com/a/b/c", Url.parse "https://example.com/a/d/e?x=1#h" with
     | .ok b, .ok t =>
       (Url.makeRelative b t, (b.join "../d/e?x=1#h").toOption.map Url.href)
     | _, _ => (none, none)) =
      (some "../d/e?x=1#h", some "https://example.com/a/d/e?x=1#h") := by
  decide

/-- Kernel reduction in {lit}`module` mode for {name}`Url.makeRelative` on {lit}`file:` Windows drive paths. -/
theorem mod_makeRelative_file_drive :
    (match Url.parse "file:///C:/a/b", Url.parse "file:///C:/a/c" with
     | .ok b, .ok t => Url.makeRelative b t
     | _, _ => none) = some "c" := by
  have hb : Url.parse "file:///C:/a/b" =
      .ok { scheme := "file", host := some (.domain ""), path := .segments ["C:", "a", "b"] } := rfl
  have ht : Url.parse "file:///C:/a/c" =
      .ok { scheme := "file", host := some (.domain ""), path := .segments ["C:", "a", "c"] } := rfl
  rw [hb, ht]
  decide

/-- Kernel reduction in {lit}`module` mode for {module}`Url.Query` operations. -/
theorem mod_query_checks :
    Url.Query.parse "a=1&b=hello+world&a=2" = [("a", "1"), ("b", "hello world"), ("a", "2")] ∧
    Url.Query.serialize [("a", "1"), ("b", "hello world")] = "a=1&b=hello+world" ∧
    Url.Query.getAll (Url.Query.setPair [("a", "1"), ("b", "2"), ("a", "3")] "a" "9") "a" = ["9"] ∧
    Url.Query.get? (Url.Query.removeKey [("a", "1"), ("b", "2")] "a") "a" = none := by
  decide

/-- Kernel reduction in {lit}`module` mode for RFC 3492 {module}`Url.Punycode` codecs. -/
theorem mod_punycode_checks :
    (Url.Punycode.encode "bücher").toOption = some "bcher-kva" ∧
    (Url.Punycode.decode "bcher-kva").toOption = some "bücher" ∧
    (Url.Punycode.encodeLabel "münchen").toOption = some "xn--mnchen-3ya" ∧
    (Url.Punycode.decodeLabel "xn--mnchen-3ya").toOption = some "münchen" := by
  decide

/-- Kernel reduction in {lit}`module` mode for {name}`Url.Ipv4Addr`, {name}`Url.Ipv6Addr`, and {name}`Url.Host.parseRfc3986`. -/
theorem mod_ip_and_host_checks :
    ((Url.Ipv4Addr.parseStrict "192.0.2.1").toOption.map Url.Ipv4Addr.format = some "192.0.2.1") ∧
    ((Url.Ipv4Addr.parseWhatwg "0x7f.1").toOption.map Url.Ipv4Addr.format = some "127.0.0.1") ∧
    ((Url.Ipv6Addr.parse "2001:0db8:0000:0000::1").toOption.map Url.Ipv6Addr.format = some "2001:db8::1") ∧
    ((Url.Host.parseRfc3986 "[v1.fe]").toOption = some (.opaque "[v1.fe]")) := by
  decide

/-- Kernel reduction in {lit}`module` mode for percent-encoding, strict UTF-8 decoding, and arbitrary-precision decimal formatting. -/
theorem mod_percent_and_nat_checks :
    Url.percentEncodeFragment "/$defs/a b%c" = "/$defs/a%20b%25c" ∧
    Url.percentDecode "a%20b%C3%A9" = "a bé" ∧
    Url.percentDecodeUtf8? "a%20b%C3%A9" = some "a bé" ∧
    Url.percentDecodeUtf8? "%FF" = none ∧
    Url.natToDecString (10 ^ 25) = "10000000000000000000000000" := by
  decide

/-- Kernel reduction in {lit}`module` mode for {module}`Url.RFC3986` resolution, normalization, fragments, and validators. -/
theorem mod_rfc3986_checks :
    Url.RFC3986.resolve "http://a/b/c/d;p?q" "../g" = "http://a/b/g" ∧
    Url.RFC3986.splitFragment "https://example.com/s#/$defs/x" =
      ("https://example.com/s", some "/$defs/x") ∧
    Url.RFC3986.normalizeBase "hTtP://exAmpLe.com:080/a/b/../%7Efoo/%c2%b1#frag" =
      "http://example.com/a/~foo/%C2%B1" ∧
    Url.RFC3986.normalize "../a" = "../a" ∧
    Url.RFC3986.isPlainNameFragment "anchor1" = true ∧
    Url.RFC3986.isPlainNameFragment "/ptr" = false ∧
    Url.RFC3986.isValidUri "https://example.com/a?b=1#c" = true ∧
    Url.RFC3986.isValidUri "//example.com/a" = false ∧
    Url.RFC3986.isValidIri "http://ƒøø.ßår/?∂éœ=πîx#πîüx" = true := by
  decide

/-- Kernel reduction in {lit}`module` mode for {name}`Url` ↔ {name}`Url.RFC3986.Reference` bridges and {name}`Ord` comparisons. -/
theorem mod_bridge_and_ord_checks :
    (let u : Url :=
      { scheme := "https"
        host := some (.domain "a.b")
        path := .segments ["c"]
        query := some "k=1"
        fragment := some "f" }
     let r := Url.RFC3986.Reference.ofUrl u
     r.format == u.format && r.toUrl.toOption == some u) = true ∧
    compare (Url.RFC3986.parse "http://a.example/") (Url.RFC3986.parse "http://b.example/") = .lt := by
  decide

end ModuleProofTests
