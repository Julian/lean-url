module

public import Url.RFC3986.Proofs

@[expose] public section

namespace Test.Rfc3986Runner

open Url
open Url.RFC3986

/-!
# RFC 3986 & RFC 3987 Test Suite

Kernel-checked {lit}`by decide` verification tests plus comprehensive runtime
checks covering RFC 3986 §5.4.1 Normal, §5.4.2 Abnormal, §5.2.4 dot-segment
removal, §6.2 normalization, strict RFC 3986 / RFC 3987 acceptance and rejection
vectors (including JSON Schema Test Suite vectors), structured {name}`Authority`
parsing, JSON serialization round-trips, and {lit}`referencing-suite` edge cases.
-/

/-!
## Kernel-Reducible {lit}`by decide` Checks
-/

/-- Kernel reduction check for {name}`Url.RFC3986.resolve` on RFC 3986 §5.4.1 / §5.4.2 examples. -/
theorem decide_resolve_normal :
    Url.RFC3986.resolve "http://a/b/c/d;p?q" "../g" = "http://a/b/g" := by decide

/-- Kernel reduction check for {name}`Url.RFC3986.resolve` clamping excess {lit}`..` segments. -/
theorem decide_resolve_abnormal :
    Url.RFC3986.resolve "http://a/b/c/d;p?q" "../../../../g" = "http://a/g" := by decide

/-- Kernel reduction check for {name}`Url.RFC3986.resolve` with strict scheme handling. -/
theorem decide_resolve_strict_scheme :
    Url.RFC3986.resolve "http://a/b/c/d;p?q" "http:g" = "http:g" := by decide

/-- Kernel reduction check for {name}`Url.RFC3986.splitFragment`. -/
theorem decide_splitFragment :
    Url.RFC3986.splitFragment "https://example.com/schema#/$defs/foo" =
      ("https://example.com/schema", some "/$defs/foo") := by decide

/-- Kernel reduction check for {name}`Url.RFC3986.normalizeBase`. -/
theorem decide_normalizeBase :
    Url.RFC3986.normalizeBase "hTtP://exAmpLe.com:80/a/b/../%7Efoo/%c2%b1#frag" =
      "http://example.com/a/~foo/%C2%B1" := by decide

/-- Kernel reduction check for {name}`Url.percentDecode`. -/
theorem decide_percentDecode :
    Url.percentDecode "hello%20%C3%A9%5E" = "hello é^" := by decide

/-- Kernel reduction check for {name}`Url.RFC3986.isPlainNameFragment`. -/
theorem decide_isPlainNameFragment :
    Url.RFC3986.isPlainNameFragment "myAnchor" = true ∧
    Url.RFC3986.isPlainNameFragment "/$defs/foo" = false ∧
    Url.RFC3986.isPlainNameFragment "" = false := by decide

/-- Kernel reduction check for strict RFC 3986 and RFC 3987 predicates. -/
theorem decide_strict_validators :
    Url.RFC3986.isValidUri "https://example.com:443/a?b=1#c" = true ∧
    Url.RFC3986.isValidUri "//example.com/a" = false ∧
    Url.RFC3986.isValidReference "//[V1.fe]/p" = true ∧
    Url.RFC3986.isValidReference "1:b" = false ∧
    Url.RFC3986.isValidIri "http://ƒøø.ßår/?∂éœ=πîx#πîüx" = true ∧
    Url.RFC3986.isValidIriReference "/âππ" = true := by decide

/-- Kernel reduction check for structured {name}`Authority.parseStrict`. -/
theorem decide_authority_parse :
    Url.RFC3986.Authority.parseStrict "user@192.168.0.1:8080" =
      .ok { userinfo := some "user"
            host := .ipv4 { a := 192, b := 168, c := 0, d := 1 }
            port := some 8080 } := rfl

/-!
## Runtime Test Vectors
-/

/-- Assert equality in an {name}`IO` test case, printing diagnostic output on mismatch. -/
def checkEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Bool := do
  if actual == expected then
    pure true
  else
    IO.eprintln s!"FAIL [{label}]:\n  actual:   {repr actual}\n  expected: {repr expected}"
    pure false

/-- Structural equality for {name}`Except` values. -/
def exceptEq {ε α : Type} [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .ok a, .ok b => a == b
  | .error e1, .error e2 => e1 == e2
  | _, _ => false

/-- Assert equality of two {name}`Except` values in an {name}`IO` test case. -/
def checkExceptEq {ε α : Type} [BEq ε] [BEq α] [Repr ε] [Repr α]
    (label : String) (actual expected : Except ε α) : IO Bool := do
  if exceptEq actual expected then
    pure true
  else
    IO.eprintln s!"FAIL [{label}]:\n  actual:   {repr actual}\n  expected: {repr expected}"
    pure false

/-- RFC 3986 §5.4.1 Normal Examples (base {lit}`http://a/b/c/d;p?q`). -/
def normalResolutionCases : List (String × String) :=
  [ ("g:h",           "g:h")
  , ("g",             "http://a/b/c/g")
  , ("./g",           "http://a/b/c/g")
  , ("g/",            "http://a/b/c/g/")
  , ("/g",            "http://a/g")
  , ("//g",           "http://g")
  , ("?y",            "http://a/b/c/d;p?y")
  , ("g?y",           "http://a/b/c/g?y")
  , ("#s",            "http://a/b/c/d;p?q#s")
  , ("g#s",           "http://a/b/c/g#s")
  , ("g?y#s",         "http://a/b/c/g?y#s")
  , (";x",            "http://a/b/c/;x")
  , ("g;x",           "http://a/b/c/g;x")
  , ("g;x?y#s",       "http://a/b/c/g;x?y#s")
  , ("",              "http://a/b/c/d;p?q")
  , (".",             "http://a/b/c/")
  , ("./",            "http://a/b/c/")
  , ("..",            "http://a/b/")
  , ("../",           "http://a/b/")
  , ("../g",          "http://a/b/g")
  , ("../..",         "http://a/")
  , ("../../",        "http://a/")
  , ("../../g",       "http://a/g")
  ]

/-- RFC 3986 §5.4.2 Abnormal Examples (base {lit}`http://a/b/c/d;p?q`). -/
def abnormalResolutionCases : List (String × String) :=
  [ ("../../../g",    "http://a/g")
  , ("../../../../g", "http://a/g")
  , ("/./g",          "http://a/g")
  , ("/../g",         "http://a/g")
  , ("g.",            "http://a/b/c/g.")
  , (".g",            "http://a/b/c/.g")
  , ("g..",           "http://a/b/c/g..")
  , ("..g",           "http://a/b/c/..g")
  , ("./../g",        "http://a/b/g")
  , ("./g/.",         "http://a/b/c/g/")
  , ("g/./h",         "http://a/b/c/g/h")
  , ("g/../h",        "http://a/b/c/h")
  , ("g;x=1/./y",     "http://a/b/c/g;x=1/y")
  , ("g;x=1/../y",    "http://a/b/c/y")
  , ("g?y/./x",       "http://a/b/c/g?y/./x")
  , ("g?y/../x",      "http://a/b/c/g?y/../x")
  , ("g#s/./x",       "http://a/b/c/g#s/./x")
  , ("g#s/../x",      "http://a/b/c/g#s/../x")
  , ("http:g",        "http:g")
  ]

/-- RFC 3986 §6.2 & {lit}`referencing-suite` normalization test cases. -/
def normalizationCases : List (String × String) :=
  [ ("hTtP://example.com/case-insensitive-scheme",  "http://example.com/case-insensitive-scheme")
  , ("http://exAmpLe.com/case-insensitive-host",    "http://example.com/case-insensitive-host")
  , ("hTtP://exAmpLe.com/case-SENSITIVE-path",      "http://example.com/case-SENSITIVE-path")
  , ("http://example.com/escapes/a%c2%b1b",         "http://example.com/escapes/a%C2%B1b")
  , ("http://example.com/unreserved/%7Efoo",        "http://example.com/unreserved/~foo")
  , ("http://example.com:80/default/port",          "http://example.com/default/port")
  , ("https://example.com:443/secure",              "https://example.com/secure")
  , ("ws://example.com:80/sock",                    "ws://example.com/sock")
  , ("wss://example.com:443/sock",                  "wss://example.com/sock")
  , ("ftp://example.com:21/file",                   "ftp://example.com/file")
  , ("http://example.com:/empty/port",              "http://example.com/empty/port")
  , ("http://example.com:8080/nondefault",          "http://example.com:8080/nondefault")
  , ("http://example.com/a/b/../c/./d",             "http://example.com/a/c/d")
  , ("http://example.com/id/a/b/../c/./d",          "http://example.com/id/a/c/d")
  , ("http://example.com/a/%2e%2e/b",               "http://example.com/b")
  , ("http://[2001:DB8::1]:80/v6",                  "http://[2001:db8::1]/v6")
  , ("http://User:Pass@Example.COM/p",              "http://User:Pass@example.com/p")
  , ("http://example.com/p#/Defs/Foo%20Bar",        "http://example.com/p#/Defs/Foo%20Bar")
  , ("tag:BOWTIE.REPORT,2023-11:referencing-suite-tag-uris-id",
     "tag:BOWTIE.REPORT,2023-11:referencing-suite-tag-uris-id")
  , ("URN:ISBN:0451450523",                         "urn:ISBN:0451450523")
  , ("../a",                                        "../a")
  , ("./a/b/../c",                                  "./a/b/../c")
  , ("http://example.com:080/a",                    "http://example.com/a")
  , ("https://example.com:00443/a",                 "https://example.com/a")
  ]

/-- {lit}`referencing-suite` {lit}`relative-uri-resolution.json` test cases. -/
def referencingSuiteResolutionCases : List (String × String × String) :=
  let base := "http://example.com/a/b/c?q=1"
  let baseWithFrag := "http://example.com/a/b/c?q=1#/sub"
  [ (base,         "g",            "http://example.com/a/b/g")
  , (base,         "./g",          "http://example.com/a/b/g")
  , (base,         ".",            "http://example.com/a/b/")
  , (base,         "./",           "http://example.com/a/b/")
  , (base,         "../g",         "http://example.com/a/g")
  , (base,         "..",           "http://example.com/a/")
  , (base,         "../",          "http://example.com/a/")
  , (base,         "../../g",      "http://example.com/g")
  , (base,         "../../../g",   "http://example.com/g")
  , (base,         "/g",           "http://example.com/g")
  , (base,         "/a/b/../g",    "http://example.com/a/g")
  , (base,         "//example.org/g", "http://example.org/g")
  , (base,         "?y=2",         "http://example.com/a/b/c?y=2")
  , (base,         "g?y=2",        "http://example.com/a/b/g?y=2")
  , (base,         "",             "http://example.com/a/b/c?q=1")
  , (base,         "#/doc",        "http://example.com/a/b/c?q=1#/doc")
  , (baseWithFrag, "g",            "http://example.com/a/b/g")
  , (baseWithFrag, "",             "http://example.com/a/b/c?q=1")
  ]

/-- Strict RFC 3986 {lit}`URI` validation vectors (from JSON Schema Test Suite {lit}`uri.json`). -/
def strictUriCases : List (String × Bool) :=
  [ ("http://foo.bar/?baz=qux#quux", true)
  , ("http://foo.com/blah_(wikipedia)_blah#cite-1", true)
  , ("http://foo.bar/?q=Test%20URL-encoded%20stuff", true)
  , ("http://xn--nw2a.xn--j6w193g/", true)
  , ("http://-.~_!$&'()*+,;=:%40:80%2f::::::@example.com", true)
  , ("http://223.255.255.254", true)
  , ("ftp://ftp.is.co.za/rfc/rfc1808.txt", true)
  , ("http://www.ietf.org/rfc/rfc2396.txt", true)
  , ("ldap://[2001:db8::7]/c=GB?objectClass?one", true)
  , ("mailto:John.Doe@example.com", true)
  , ("news:comp.infosystems.www.servers.unix", true)
  , ("tel:+1-816-555-1212", true)
  , ("urn:oasis:names:specification:docbook:dtd:xml:4.1.2", true)
  , ("http://087.10.0.1/", true)
  , ("http://999.999.999.999/", true)
  , ("http://[V1.fe]/p", true)
  , ("//foo.bar/?baz=qux#quux", false)
  , ("/abc", false)
  , ("\\\\WINDOWS\\fileshare", false)
  , ("abc", false)
  , ("http:// shouldfail.com", false)
  , (":// should fail", false)
  , ("bar,baz:foo", false)
  , ("https://[@example.org/test.txt", false)
  , ("https://example.org/foobar®.txt", false)
  , ("https://example.org/foobar\\.txt", false)
  , ("https://example.org/foobar\".txt", false)
  , ("https://example.org/foobar<>.txt", false)
  , ("https://example.org/foobar{}.txt", false)
  , ("https://example.org/foobar^.txt", false)
  , ("https://example.org/foobar`.txt", false)
  , ("https://example.org/foo bar.txt", false)
  , ("https://example.org/foobar|.txt", false)
  , ("http://example.com/%6G", false)
  , ("http://example.com/%A", false)
  , ("http://example.com/%", false)
  , ("1http://example.com", false)
  , ("ht_tp://example.com", false)
  , ("http://example.com:abc/path", false)
  , ("http://[::ffff:01.2.3.4]", false)
  , ("http:/[::1]", false)
  , ("http://foo.bar/\n", false)
  , ("http://example.com/#a#b", false)
  ]

/-- Strict RFC 3986 {lit}`URI-reference` vectors (from JSON Schema Test Suite {lit}`uri-reference.json`). -/
def strictUriRefCases : List (String × Bool) :=
  [ ("http://foo.bar/?baz=qux#quux", true)
  , ("//foo.bar/?baz=qux#quux", true)
  , ("/abc", true)
  , ("\\\\WINDOWS\\fileshare", false)
  , ("abc", true)
  , ("#fragment", true)
  , ("#frag\\ment", false)
  , ("/foobar®.txt", false)
  , ("https://example.org/foobar\\.txt", false)
  , ("http://087.10.0.1/", true)
  , ("http://999.999.999.999/", true)
  , ("", true)
  , ("?query=1", true)
  , ("//", true)
  , ("/%zz", false)
  , ("/a\"b", false)
  , ("/[::1]", false)
  , ("//example.com:abc/p", false)
  , ("//a@b@example.com/", false)
  , ("//[::ffff:192.168.0.01]/p", false)
  , ("1:b", false)
  , ("./this:that", true)
  , ("/p\n", false)
  , ("//[V1.fe]/p", true)
  ]

/-- Strict RFC 3987 {lit}`IRI` vectors (from JSON Schema Test Suite {lit}`iri.json` plus boundary checks). -/
def strictIriCases : List (String × Bool) :=
  [ ("http://ƒøø.ßår/?∂éœ=πîx#πîüx", true)
  , ("http://ƒøø.com/blah_(wîkïpédiå)_blah#ßité-1", true)
  , ("http://ƒøø.ßår/?q=Test%20URL-encoded%20stuff", true)
  , ("http://ƒøø.ßår/%6G", false)
  , ("http://ƒøø.ßår/%A", false)
  , ("http://ƒøø.ßår/%", false)
  , ("http://-.~_!$&'()*+,;=:%40:80%2f::::::@example.com", true)
  , ("http://[2001:0db8:85a3:0000:0000:8a2e:0370:7334]", true)
  , ("http://2001:0db8:85a3:0000:0000:8a2e:0370:7334", false)
  , ("/abc", false)
  , ("\\\\WINDOWS\\filëßåré", false)
  , ("âππ", false)
  , ("http://[::ffff:192.168.0.01]", false)
  , ("http://[2001:db8::1]", true)
  , ("http://ƒøø.ßår/\n", false)
  , ("http://[V1.fe]", true)
  , ("http://192.168.0.1/p", true)
  , ("urn:example:resource", true)
  , ("file:/etc/hosts", true)
  , ("http://ƒøø.ßår/𐌀", true)
  , ("http://ƒøø.ßår/?q=󰀀", true)
  -- iprivate is forbidden outside iquery (path & fragment)
  , ("http://ƒøø.ßår/󰀀", false)
  , ("http://ƒøø.ßår/#󰀀", false)
  -- C1 control (U+0085) and Unicode noncharacters (U+FDD0, U+1FFFE) forbidden in ucschar
  , ("http://example.com/" ++ String.singleton (Char.ofNat 0x0085), false)
  , ("http://example.com/" ++ String.singleton (Char.ofNat 0xFDD0), false)
  , ("http://example.com/" ++ String.singleton (Char.ofNat 0x1FFFE), false)
  ]

/-- Strict RFC 3987 {lit}`IRI-reference` vectors (from JSON Schema Test Suite {lit}`iri-reference.json`). -/
def strictIriRefCases : List (String × Bool) :=
  [ ("http://ƒøø.ßår/?∂éœ=πîx#πîüx", true)
  , ("//ƒøø.ßår/?∂éœ=πîx#πîüx", true)
  , ("/âππ", true)
  , ("\\\\WINDOWS\\filëßåré", false)
  , ("âππ", true)
  , ("#ƒrägmênt", true)
  , ("#ƒräg\\mênt", false)
  , ("//[::ffff:192.168.0.01]/p", false)
  , ("//[2001:db8::1]/p", true)
  , ("/âππ/𐌀", true)
  , ("?q=󰀀", true)
  , ("/âππ\n", false)
  ]

/-- Execute all RFC 3986 and RFC 3987 runtime test suites, returning {lit}`(passed, failed)`. -/
def run : IO (Nat × Nat) := do
  let mut passed := 0
  let mut failed := 0
  let record (ok : Bool) (p f : Nat) : Nat × Nat :=
    if ok then (p + 1, f) else (p, f + 1)

  -- 1. RFC 3986 §5.4.1 Normal Examples
  let base := "http://a/b/c/d;p?q"
  let baseRef := parse base
  for (refStr, expected) in normalResolutionCases do
    let ok1 ← checkEq s!"§5.4.1 resolve {refStr}" (resolve base refStr) expected
    (passed, failed) := record ok1 passed failed
    let ok2 ← checkEq s!"§5.4.1 resolveUnnormalized {refStr}"
      (resolveUnnormalized baseRef (parse refStr)).format expected
    (passed, failed) := record ok2 passed failed

  -- 2. RFC 3986 §5.4.2 Abnormal Examples
  for (refStr, expected) in abnormalResolutionCases do
    let ok1 ← checkEq s!"§5.4.2 resolve {refStr}" (resolve base refStr) expected
    (passed, failed) := record ok1 passed failed
    let ok2 ← checkEq s!"§5.4.2 resolveUnnormalized {refStr}"
      (resolveUnnormalized baseRef (parse refStr)).format expected
    (passed, failed) := record ok2 passed failed

  -- 3. RFC 3986 §5.2.4 removeDotSegments worked examples
  for (inp, expected) in
      [ ("/a/b/c/./../../g", "/a/g")
      , ("mid/content=5/../6", "mid/6")
      , ("", "")
      , (".", "")
      , ("..", "")
      , ("/.", "/")
      , ("/..", "/") ] do
    let ok ← checkEq s!"§5.2.4 removeDotSegments {inp}" (removeDotSegments inp) expected
    (passed, failed) := record ok passed failed

  -- 4. RFC 3986 §6.2 & referencing-suite normalization
  for (inp, expected) in normalizationCases do
    let ok ← checkEq s!"§6.2 normalize {inp}" (normalize inp) expected
    (passed, failed) := record ok passed failed

  -- 5. referencing-suite relative URI resolution
  for (b, r, expected) in referencingSuiteResolutionCases do
    let ok ← checkEq s!"referencing-suite resolve ({b}, {r})" (resolve b r) expected
    (passed, failed) := record ok passed failed

  -- 6. Strict RFC 3986 URI vectors
  for (inp, expected) in strictUriCases do
    let ok ← checkEq s!"isValidUri {repr inp}" (isValidUri inp) expected
    (passed, failed) := record ok passed failed

  -- 7. Strict RFC 3986 URI-reference vectors
  for (inp, expected) in strictUriRefCases do
    let ok ← checkEq s!"isValidReference {repr inp}" (isValidReference inp) expected
    (passed, failed) := record ok passed failed

  -- 8. Strict RFC 3987 IRI vectors
  for (inp, expected) in strictIriCases do
    let ok ← checkEq s!"isValidIri {repr inp}" (isValidIri inp) expected
    (passed, failed) := record ok passed failed

  -- 9. Strict RFC 3987 IRI-reference vectors
  for (inp, expected) in strictIriRefCases do
    let ok ← checkEq s!"isValidIriReference {repr inp}" (isValidIriReference inp) expected
    (passed, failed) := record ok passed failed

  -- 10. Structured Authority parsing & formatting
  let okAuth1 ← checkExceptEq "Authority ipv4+port+ui"
    (Authority.parseStrict "user:pass@192.168.1.1:8080")
    (.ok { userinfo := some "user:pass"
           host := .ipv4 { a := 192, b := 168, c := 1, d := 1 }
           port := some 8080 })
  (passed, failed) := record okAuth1 passed failed

  let okAuth2 ← checkExceptEq "Authority empty port"
    (Authority.parseStrict "example.com:")
    (.ok { userinfo := none, host := .domain "example.com", port := none })
  (passed, failed) := record okAuth2 passed failed

  let okAuth3 ← checkExceptEq "Authority ipv6+port"
    ((Authority.parseStrict "[2001:db8::7]:389").map Authority.format)
    (.ok "[2001:db8::7]:389")
  (passed, failed) := record okAuth3 passed failed

  let okAuth4 ← checkExceptEq "Authority IPvFuture"
    ((Authority.parseStrict "[V1.fe]:80").map Authority.format)
    (.ok "[V1.fe]:80")
  (passed, failed) := record okAuth4 passed failed

  let okAuth5 ← checkExceptEq "Authority port 0"
    ((Authority.parseStrict "example.com:0").map (·.port))
    (.ok (some (0 : UInt16)))
  (passed, failed) := record okAuth5 passed failed

  let okAuth6 ← checkExceptEq "Authority port 65535"
    ((Authority.parseStrict "example.com:65535").map (·.port))
    (.ok (some (65535 : UInt16)))
  (passed, failed) := record okAuth6 passed failed

  let okAuth7 ← checkExceptEq "Authority port overflow"
    (Authority.parseStrict "example.com:65536")
    (.error .invalidPort)
  (passed, failed) := record okAuth7 passed failed

  let okAuth8 ← checkEq "Authority double @"
    (Authority.parseStrict "a@b@example.com" |>.isOk)
    false
  (passed, failed) := record okAuth8 passed failed

  let okAuth9 ← checkExceptEq "Authority unclosed ["
    (Authority.parseStrict "[::1")
    (.error .invalidIpv6Address)
  (passed, failed) := record okAuth9 passed failed

  let okAuth10 ← checkExceptEq "Authority trailing after ]"
    (Authority.parseStrict "[::1]junk")
    (.error .invalidAuthority)
  (passed, failed) := record okAuth10 passed failed

  let okAuth11 ← checkExceptEq "Authority reg-name fallback 087.10.0.1"
    (Authority.parseStrict "087.10.0.1")
    (.ok { userinfo := none, host := .domain "087.10.0.1", port := none })
  (passed, failed) := record okAuth11 passed failed

  let okAuth12 ← checkEq "Reference.parseAuthority?"
    (match (parse "https://user@[::1]:443/p").parseAuthority? with
     | some (.ok a) => a.format == "user@[::1]:443"
     | _ => false)
    true
  (passed, failed) := record okAuth12 passed failed

  -- 11. JSON ToJson / FromJson round-trip on Reference
  let sampleRef := parse "https://example.com:8443/a/b?x=1#frag"
  let okJson1 ← checkExceptEq "JSON round-trip valid Reference"
    (Lean.fromJson? (Lean.toJson sampleRef) : Except String Reference)
    (.ok sampleRef)
  (passed, failed) := record okJson1 passed failed

  let okJson2 ← checkEq "JSON FromJson rejects invalid URI-reference"
    ((Lean.fromJson? (Lean.Json.str "https://example.com/%ZZ") : Except String Reference).isOk)
    false
  (passed, failed) := record okJson2 passed failed

  pure (passed, failed)

/-- Run the RFC 3986 / RFC 3987 test suite and return process exit status. -/
def runExit : IO UInt32 := do
  let (passed, failed) ← run
  IO.println s!"RFC 3986 / RFC 3987 tests: {passed} passed, {failed} failed"
  pure (if failed == 0 then 0 else 1)

end Test.Rfc3986Runner
