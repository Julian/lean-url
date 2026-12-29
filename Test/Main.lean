import Lean.Data.Json
import Url
import Url.RFC3986
import Test.WptRunner
import Test.Rfc3986Runner

/-!
# Unified {lit}`lean-url` Test Driver

Executes all runtime conformance and unit suites:
1. WPT WHATWG URL Standard {lit}`urltestdata.json` and {lit}`setters_tests.json` ({module}`Test.WptRunner`).
2. RFC 3986 §5.4.1 / §5.4.2 / §6.2, RFC 3987 IRI, JSON Schema format, and {lit}`referencing-suite` ({module}`Test.Rfc3986Runner`).
3. Unit suites for {name}`Url.makeRelative`, {name}`Url.parseWithParams`, {name}`Url.options`,
   {module}`Url.Query`, RFC 3492 §7.1 {module}`Url.Punycode`, {name}`Url.Ipv4Addr` / {name}`Url.Ipv6Addr`,
   {name}`Url.Origin`, JSON codecs, and {name}`Url` ↔ {name}`Url.RFC3986.Reference` bridges.
-/

namespace Test.MainSuite

open Lean

private def checkEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Bool := do
  if actual == expected then
    pure true
  else
    IO.eprintln s!"FAIL [{label}]:\n  actual:   {repr actual}\n  expected: {repr expected}"
    pure false

private def record (ok : Bool) (p f : Nat) : Nat × Nat :=
  if ok then (p + 1, f) else (p, f + 1)

/-- RFC 3492 §7.1 official Punycode test vectors ({lit}`(unicode, punycode)`). -/
def rfc3492Vectors : List (String × String × String) :=
  [ ("(A) Arabic",              "ليهمابتكلموشعربي؟",                                 "egbpdaj6bu4bxfgehfvwxn")
  , ("(B) Chinese simplified",  "他们为什么不说中文",                               "ihqwcrb4cv8a8dqg056pqjye")
  , ("(C) Chinese traditional", "他們爲什麽不說中文",                               "ihqwctvzc91f659drss3x8bo0yb")
  , ("(D) Czech",               "Pročprostěnemluvíčesky",                           "Proprostnemluvesky-uyb24dma41a")
  , ("(E) Hebrew",              "למההםפשוטלאמדבריםעברית",                           "4dbcagdahymbxekheh6e0a7fei0b")
  , ("(F) Hindi",               "यहलोगहिन्दीक्योंनहींबोलसकतेहैं",                   "i1baa7eci9glrd9b2ae1bj0hfcgg6iyaf8o0a1dig0cd")
  , ("(G) Japanese",            "なぜみんな日本語を話してくれないのか",             "n8jok5ay5dzabd5bym9f0cm5685rrjetr6pdxa")
  , ("(H) Korean",              "세계의모든사람들이한국어를이해한다면얼마나좋을까", "989aomsvi5e83db1d2a355cv1e0vak1dwrv93d5xbh15a0dt30a5jpsd879ccm6fea98c")
  , ("(I) Russian",             "почемужеонинеговорятпорусски",                     "b1abfaaepdrnnbgefbadotcwatmq2g4l")
  , ("(J) Spanish",             "PorquénopuedensimplementehablarenEspañol",         "PorqunopuedensimplementehablarenEspaol-fmd56a")
  , ("(K) Vietnamese",          "TạisaohọkhôngthểchỉnóitiếngViệt",                  "TisaohkhngthchnitingVit-kjcr8268qyxafd2f1b9g")
  , ("(L) 3B",                  "3年B組金八先生",                                   "3B-ww4c5e180e575a65lsy2b")
  , ("(M) SUPER-MONKEYS",       "安室奈美恵-with-SUPER-MONKEYS",                    "-with-SUPER-MONKEYS-pc58ag80a8qai00g7n9n")
  , ("(N) Hello-Another-Way",   "Hello-Another-Way-それぞれの場所",                 "Hello-Another-Way--fc4qua05auwb3674vfr0b")
  , ("(O) 2",                   "ひとつ屋根の下2",                                  "2-u9tlzr9756bt3uc0v")
  , ("(P) MajiKoi5",            "MajiでKoiする5秒前",                               "MajiKoi5-783gue6qz075azm5e")
  , ("(Q) de",                  "パフィーdeルンバ",                                 "de-jg4avhby1noc0d")
  , ("(R) speed",               "そのスピードで",                                   "d9juau41awczczp")
  , ("(S) ASCII with hyphen",   "-> $1.00 <-",                                      "-> $1.00 <--")
  ]

/-- Run all additional unit tests covering ergonomic APIs, Punycode, IP addresses, origins,
JSON codecs, and WHATWG ↔ RFC 3986 bridges. -/
def runUnitTests : IO (Nat × Nat) := do
  let mut passed := 0
  let mut failed := 0

  -- 1. Url.makeRelative + round-trip via Url.join (including file: Windows drive & double-slash paths)
  let relCases : List (String × String × Option String) :=
    [ ("https://example.com/a/b/c",         "https://example.com/a/b/c",         some "")
    , ("https://example.com/a/b/c",         "https://example.com/a/b/c#sec",     some "#sec")
    , ("https://example.com/a/b/c",         "https://example.com/a/b/c?x=1#sec", some "?x=1#sec")
    , ("https://example.com/a/b/c",         "https://example.com/a/b/d",         some "d")
    , ("https://example.com/a/b/c",         "https://example.com/a/d/e",         some "../d/e")
    , ("https://example.com/a/b/c",         "https://example.com/x",             some "../../x")
    , ("https://example.com/a/b/c?q=1",     "https://example.com/a/b/c",         some "c")
    , ("https://example.com/a/b/",          "https://example.com/a/b/foo:bar",   some "./foo:bar")
    , ("https://example.com/a",             "https://other.com/a",               none)
    , ("http://example.com/a",              "https://example.com/a",             none)
    , ("mailto:a@example.com",              "mailto:b@example.com",              none)
    , ("file:///C:/a/b",                    "file:///C:/a/c",                    some "c")
    , ("file:///C:/a/b",                    "file:///C:/d/e",                    some "../d/e")
    , ("file:///C:/a/b",                    "file:///D:/x/y",                    some "/D:/x/y")
    , ("file:///C:/a/b",                    "file:///C:",                        some "/C:")
    , ("file:///C:?q=1",                    "file:///C:",                        some "/C:")
    , ("file:///C:/a/b",                    "file:///other",                     none)
    , ("file:///a/b",                       "file:///a/C:",                      some "./C:")
    ]
  for (baseStr, targetStr, expected) in relCases do
    match Url.parse baseStr, Url.parse targetStr with
    | .ok b, .ok t =>
      let actual := Url.makeRelative b t
      let ok1 ← checkEq s!"makeRelative ({baseStr}, {targetStr})" actual expected
      (passed, failed) := record ok1 passed failed
      match actual with
      | some rel =>
        let ok2 ← checkEq s!"makeRelative round-trip join ({baseStr}, {rel})"
          ((b.join rel).toOption.map Url.href) (some t.href)
        (passed, failed) := record ok2 passed failed
      | none => pure ()
    | _, _ =>
      IO.eprintln s!"FAIL: could not parse makeRelative fixture ({baseStr}, {targetStr})"
      failed := failed + 1

  -- Double-slash & Windows drive round-trip property checks (asserting `base.join rel == .ok target`)
  let roundTripPairs : List (String × String) :=
    [ ("https://example.com/a/b",   "https://example.com//x/y")
    , ("https://example.com//a/b",  "https://example.com//x/y")
    , ("https://example.com/a/b",   "https://example.com/")
    , ("file:///a/b",               "file:////x/y")
    , ("file:///C:/a/b",            "file:///C://x/y")
    , ("file:///C:/a/b?q=1",        "file:///C:/a/b")
    , ("file:///C:/a/b",            "file:///D:/a/b?k=1#f")
    , ("file:///C:/",               "file:///C:/a/b")
    ]
  for (baseStr, targetStr) in roundTripPairs do
    match Url.parse baseStr, Url.parse targetStr with
    | .ok b, .ok t =>
      match Url.makeRelative b t with
      | some rel =>
        let okRT ← checkEq s!"makeRelative double-slash/drive round-trip ({baseStr} -> {targetStr} via {rel})"
          ((b.join rel).toOption == some t) true
        (passed, failed) := record okRT passed failed
      | none =>
        IO.eprintln s!"FAIL: makeRelative unexpectedly returned none for ({baseStr}, {targetStr})"
        failed := failed + 1
    | _, _ =>
      IO.eprintln s!"FAIL: could not parse round-trip fixture ({baseStr}, {targetStr})"
      failed := failed + 1

  -- 2. Url.parseWithParams & Url.options
  let okP1 ← checkEq "parseWithParams fresh"
    ((Url.parseWithParams "https://example.com/search" [("q", "lean 4"), ("lang", "en")]).toOption.map Url.href)
    (some "https://example.com/search?q=lean+4&lang=en")
  (passed, failed) := record okP1 passed failed

  let okP2 ← checkEq "parseWithParams append existing"
    ((Url.parseWithParams "https://example.com/search?a=1" [("b", "2")]).toOption.map Url.href)
    (some "https://example.com/search?a=1&b=2")
  (passed, failed) := record okP2 passed failed

  let okP3 ← checkEq "parseWithParams empty"
    ((Url.parseWithParams "https://example.com/search?raw" []).toOption.map Url.href)
    (some "https://example.com/search?raw")
  (passed, failed) := record okP3 passed failed

  let okO1 ← checkEq "Url.options.parse absolute"
    ((Url.options.parse "https://example.com:443/p").toOption.map Url.href)
    (some "https://example.com/p")
  (passed, failed) := record okO1 passed failed

  match Url.parse "https://example.com/a/b" with
  | .ok base =>
    let okO2 ← checkEq "Url.options.withBaseUrl.parse relative"
      (((Url.options.withBaseUrl base).parse "../c?x=1").toOption.map Url.href)
      (some "https://example.com/c?x=1")
    (passed, failed) := record okO2 passed failed
  | .error _ =>
    failed := failed + 1

  -- 3. Url.Query operations
  let q0 := Url.Query.parse "a=1&b=two+words&a=3&empty="
  let okQ1 ← checkEq "Query.parse" q0 [("a", "1"), ("b", "two words"), ("a", "3"), ("empty", "")]
  (passed, failed) := record okQ1 passed failed
  let okQ2 ← checkEq "Query.get?" (Url.Query.get? q0 "a") (some "1")
  (passed, failed) := record okQ2 passed failed
  let okQ3 ← checkEq "Query.getAll" (Url.Query.getAll q0 "a") ["1", "3"]
  (passed, failed) := record okQ3 passed failed
  let q1 := Url.Query.setPair q0 "a" "9"
  let okQ4 ← checkEq "Query.setPair dedup" (Url.Query.getAll q1 "a") ["9"]
  (passed, failed) := record okQ4 passed failed
  let q2 := Url.Query.appendPair q1 "c" "café"
  let okQ5 ← checkEq "Query.serialize UTF-8"
    (Url.Query.serialize q2)
    "a=9&b=two+words&empty=&c=caf%C3%A9"
  (passed, failed) := record okQ5 passed failed
  let okQ6 ← checkEq "Query.removeKey"
    (Url.Query.get? (Url.Query.removeKey q0 "a") "a")
    none
  (passed, failed) := record okQ6 passed failed

  -- 4. RFC 3492 §7.1 Punycode vectors
  for (label, uni, expectedPuny) in rfc3492Vectors do
    let okE ← checkEq s!"Punycode.encode {label}" (Url.Punycode.encode uni).toOption (some expectedPuny)
    (passed, failed) := record okE passed failed
    let okD ← checkEq s!"Punycode.decode {label}" (Url.Punycode.decode expectedPuny).toOption (some uni)
    (passed, failed) := record okD passed failed

  -- 5. IPv4 & IPv6 parsing / formatting
  let okIp1 ← checkEq "Ipv4Addr.parseWhatwg hex"
    ((Url.Ipv4Addr.parseWhatwg "0x7f.0.0.1").toOption.map Url.Ipv4Addr.format) (some "127.0.0.1")
  (passed, failed) := record okIp1 passed failed
  let okIp2 ← checkEq "Ipv4Addr.parseWhatwg integer"
    ((Url.Ipv4Addr.parseWhatwg "2130706433").toOption.map Url.Ipv4Addr.format) (some "127.0.0.1")
  (passed, failed) := record okIp2 passed failed
  let okIp3 ← checkEq "Ipv4Addr.parseWhatwg octal + trailing dot"
    ((Url.Ipv4Addr.parseWhatwg "0177.0.0.1.").toOption.map Url.Ipv4Addr.format) (some "127.0.0.1")
  (passed, failed) := record okIp3 passed failed
  let okIp4 ← checkEq "Ipv4Addr.parseStrict rejects leading zero"
    (Url.Ipv4Addr.parseStrict "01.2.3.4").isOk false
  (passed, failed) := record okIp4 passed failed
  let okIp5 ← checkEq "Ipv6Addr RFC 5952 canonical zero compression"
    ((Url.Ipv6Addr.parse "2001:0db8:0000:0000:0001:0000:0000:0001").toOption.map Url.Ipv6Addr.format)
    (some "2001:db8::1:0:0:1")
  (passed, failed) := record okIp5 passed failed
  let okIp6 ← checkEq "Ipv6Addr RFC 5952 single zero not compressed"
    ((Url.Ipv6Addr.parse "2001:db8:0:1:1:1:1:1").toOption.map Url.Ipv6Addr.format)
    (some "2001:db8:0:1:1:1:1:1")
  (passed, failed) := record okIp6 passed failed
  let okIp7 ← checkEq "Ipv6Addr embedded IPv4"
    ((Url.Ipv6Addr.parse "::ffff:192.0.2.128").toOption.map Url.Ipv6Addr.format)
    (some "::ffff:c000:280")
  (passed, failed) := record okIp7 passed failed
  let okIp8 ← checkEq "Ipv6Addr all zeros"
    ((Url.Ipv6Addr.parse "0:0:0:0:0:0:0:0").toOption.map Url.Ipv6Addr.format)
    (some "::")
  (passed, failed) := record okIp8 passed failed

  -- 6. Url.Origin
  let originCases : List (String × String × Bool) :=
    [ ("https://example.com:443/a",                     "https://example.com",       true)
    , ("https://example.com:8443/a",                    "https://example.com:8443",  true)
    , ("http://example.com:80/a",                       "http://example.com",        true)
    , ("ws://example.com:80/sock",                      "ws://example.com",          true)
    , ("wss://example.com:9443/sock",                   "wss://example.com:9443",    true)
    , ("ftp://ftp.example.com:21/f",                    "ftp://ftp.example.com",     true)
    , ("blob:https://example.com:8443/uuid-1",          "https://example.com:8443",  true)
    , ("blob:file:///etc/hosts",                        "null",                      false)
    , ("file:///etc/hosts",                             "null",                      false)
    , ("mailto:user@example.com",                       "null",                      false)
    ]
  for (urlStr, expectedSer, expectedIsTuple) in originCases do
    match Url.parse urlStr with
    | .ok u =>
      let okO ← checkEq s!"Origin {urlStr}"
        (u.origin.asciiSerialization, u.origin.isTuple)
        (expectedSer, expectedIsTuple)
      (passed, failed) := record okO passed failed
    | .error _ =>
      IO.eprintln s!"FAIL: could not parse origin fixture {urlStr}"
      failed := failed + 1

  -- 7. JSON ToJson / FromJson codecs on Url
  match Url.parse "https://user:pw@example.com:8443/a/b?k=v#frag" with
  | .ok u =>
    let okJ1 ← checkEq "Url JSON round-trip"
      ((Lean.fromJson? (Lean.toJson u) : Except String Url).toOption)
      (some u)
    (passed, failed) := record okJ1 passed failed
    let okJ2 ← checkEq "Url FromJson rejects relative"
      ((Lean.fromJson? (Lean.Json.str "/relative/only") : Except String Url).isOk)
      false
    (passed, failed) := record okJ2 passed failed

    -- 8. Url <-> Url.RFC3986.Reference bridges
    let r := u.toRfc3986
    let okB1 ← checkEq "Bridge Reference.ofUrl format" r.format u.format
    (passed, failed) := record okB1 passed failed
    let okB2 ← checkEq "Bridge Reference.toUrl round-trip" r.toUrl? (some u)
    (passed, failed) := record okB2 passed failed
    let relRef := Url.RFC3986.parse "../c?z=2#h"
    let okB3 ← checkEq "Bridge relative Reference.toUrl? is none" relRef.toUrl? none
    (passed, failed) := record okB3 passed failed
    let okB4 ← checkEq "Bridge relative Reference.toUrlWithBase"
      ((relRef.toUrlWithBase u).toOption.map Url.href)
      (some "https://user:pw@example.com:8443/c?z=2#h")
    (passed, failed) := record okB4 passed failed

    -- 9. Strict Except setter rejections and valid updates
    let okS1 ← checkEq "setScheme rejects newline" (u.setScheme "ht\ntps").isOk false
    (passed, failed) := record okS1 passed failed
    let okS2 ← checkEq "setHost rejects path injection" (u.setHost "example.com/evil").isOk false
    (passed, failed) := record okS2 passed failed
    let okS3 ← checkEq "setHost rejects invalid port" (u.setHost "example.com:invalid").isOk false
    (passed, failed) := record okS3 passed failed
    let okS4 ← checkEq "setHostname rejects port" (u.setHostname "example.com:8080").isOk false
    (passed, failed) := record okS4 passed failed
    let okS5 ← checkEq "setPortStr rejects alpha" (u.setPortStr "abc").isOk false
    (passed, failed) := record okS5 passed failed
    let okS6 ← checkEq "setPortStr rejects trailing junk" (u.setPortStr "8080junk").isOk false
    (passed, failed) := record okS6 passed failed
    let okS7 ← checkEq "setScheme valid" ((u.setScheme "http").toOption.map Url.scheme) (some "http")
    (passed, failed) := record okS7 passed failed
    let okS8 ← checkEq "setHost valid host:port"
      ((u.setHost "other.org:9000").toOption.map (fun x => (x.hostname, x.port)))
      (some ("other.org", some 9000))
    (passed, failed) := record okS8 passed failed
    let okS9 ← checkEq "setPortStr empty clears port"
      ((u.setPortStr "").toOption.map Url.port)
      (some none)
    (passed, failed) := record okS9 passed failed

    -- 10. Url.domain
    let okDom1 ← checkEq "Url.domain on domain host" u.domain (some "example.com")
    (passed, failed) := record okDom1 passed failed
    let okDom2 ← checkEq "Url.domain on IPv4 is none"
      ((Url.parse "http://127.0.0.1/a").toOption.bind Url.domain) none
    (passed, failed) := record okDom2 passed failed
    let okDom3 ← checkEq "Url.domain on IPv6 is none"
      ((Url.parse "http://[::1]/a").toOption.bind Url.domain) none
    (passed, failed) := record okDom3 passed failed
    let okDom4 ← checkEq "Url.domain on mailto is none"
      ((Url.parse "mailto:a@b.com").toOption.bind Url.domain) none
    (passed, failed) := record okDom4 passed failed

    -- 11. Url-level query & path-segment helpers
    let uq1 := u.appendQueryPair "k" "v2" |>.appendQueryPair "x" "hello world"
    let okUQ1 ← checkEq "Url.queryGet?" (uq1.queryGet? "k") (some "v")
    (passed, failed) := record okUQ1 passed failed
    let okUQ2 ← checkEq "Url.queryGetAll" (uq1.queryGetAll "k") ["v", "v2"]
    (passed, failed) := record okUQ2 passed failed
    let uq2 := uq1.setQueryPair "k" "only"
    let okUQ3 ← checkEq "Url.setQueryPair" (uq2.queryGetAll "k") ["only"]
    (passed, failed) := record okUQ3 passed failed
    let uq3 := uq2.removeQueryKey "k"
    let okUQ4 ← checkEq "Url.removeQueryKey" (uq3.queryGet? "k") none
    (passed, failed) := record okUQ4 passed failed
    let uq4 := uq3.setQueryPairs [("a", "1"), ("b", "2")]
    let okUQ5 ← checkEq "Url.setQueryPairs" uq4.query (some "a=1&b=2")
    (passed, failed) := record okUQ5 passed failed
    let uq5 := uq4.setQueryPairs []
    let okUQ6 ← checkEq "Url.setQueryPairs empty clears query" uq5.query none
    (passed, failed) := record okUQ6 passed failed

    let okUP1 ← checkEq "Url.pushPathSegment escapes slash"
      ((u.pushPathSegment "c/d").toOption.map Url.pathname) (some "/a/b/c%2Fd")
    (passed, failed) := record okUP1 passed failed
    let okUP2 ← checkEq "Url.popPathSegment"
      ((u.popPathSegment).toOption.map Url.pathname) (some "/a")
    (passed, failed) := record okUP2 passed failed
    let okUP3 ← checkEq "Url.setPathSegments"
      ((u.setPathSegments ["x", "y z"]).toOption.map Url.pathname) (some "/x/y%20z")
    (passed, failed) := record okUP3 passed failed
  | .error _ =>
    failed := failed + 1

  -- 12. Ord instances (Url, Host, Ipv4Addr, Ipv6Addr, Origin, Reference, Authority)
  match Url.parse "http://a.example/", Url.parse "http://b.example/" with
  | .ok ua, .ok ub =>
    let okOrd1 ← checkEq "Ord Url" (compare ua ub) .lt
    (passed, failed) := record okOrd1 passed failed
    let okOrd2 ← checkEq "Ord Origin" (compare ua.origin ub.origin) .lt
    (passed, failed) := record okOrd2 passed failed
    let okOrd3 ← checkEq "Ord Origin tuple < opaque" (compare ua.origin Url.Origin.opaque) .lt
    (passed, failed) := record okOrd3 passed failed
  | _, _ => failed := failed + 1
  let okOrd4 ← checkEq "Ord Host" (compare (Url.Host.domain "a.com") (Url.Host.domain "b.com")) .lt
  (passed, failed) := record okOrd4 passed failed
  let okOrd5 ← checkEq "Ord Ipv4Addr"
    (compare (Url.Ipv4Addr.mk 127 0 0 1) (Url.Ipv4Addr.mk 127 0 0 2)) .lt
  (passed, failed) := record okOrd5 passed failed
  let okOrd6 ← checkEq "Ord Ipv6Addr"
    (compare (Url.Ipv6Addr.mk 0 0 0 0 0 0 0 1) (Url.Ipv6Addr.mk 0 0 0 0 0 0 0 2)) .lt
  (passed, failed) := record okOrd6 passed failed
  let okOrd7 ← checkEq "Ord RFC3986.Reference"
    (compare (Url.RFC3986.parse "http://a/") (Url.RFC3986.parse "http://b/")) .lt
  (passed, failed) := record okOrd7 passed failed
  let okOrd8 ← checkEq "Ord RFC3986.Authority"
    (compare
      { userinfo := none, host := Url.Host.domain "a.com", port := some 80 : Url.RFC3986.Authority }
      { userinfo := none, host := Url.Host.domain "a.com", port := some 443 : Url.RFC3986.Authority })
    .lt
  (passed, failed) := record okOrd8 passed failed

  -- 13. Host.parse, Host.parseRfc3986 IPvFuture, ParseOptions.withDomainToAscii
  let okH1 ← checkEq "Host.parse alias"
    ((Url.Host.parse "Example.COM").toOption) (some (Url.Host.domain "example.com"))
  (passed, failed) := record okH1 passed failed
  let okH2 ← checkEq "Host.parseRfc3986 IPvFuture"
    ((Url.Host.parseRfc3986 "[v1.fe]").toOption) (some (Url.Host.opaque "[v1.fe]"))
  (passed, failed) := record okH2 passed failed
  let customOpts := Url.options.withDomainToAscii (fun dom =>
    if dom == "bücher.example" then .ok "xn--bcher-kva.example" else .ok dom)
  let okH3 ← checkEq "ParseOptions.withDomainToAscii"
    ((customOpts.parse "https://bücher.example/p").toOption.map Url.href)
    (some "https://xn--bcher-kva.example/p")
  (passed, failed) := record okH3 passed failed

  -- 14. percentEncodeFragment, percentDecodeUtf8?, natToDecString (10^25), RFC 3986 normalize edge cases
  let okM1 ← checkEq "percentEncodeFragment"
    (Url.percentEncodeFragment "/$defs/a b%c") "/$defs/a%20b%25c"
  (passed, failed) := record okM1 passed failed
  let okM2 ← checkEq "percentDecodeUtf8? valid"
    (Url.percentDecodeUtf8? "caf%C3%A9") (some "café")
  (passed, failed) := record okM2 passed failed
  let okM3 ← checkEq "percentDecodeUtf8? invalid UTF-8"
    (Url.percentDecodeUtf8? "%FF") none
  (passed, failed) := record okM3 passed failed
  let okM4 ← checkEq "natToDecString (10 ^ 25)"
    (Url.natToDecString (10 ^ 25)) "10000000000000000000000000"
  (passed, failed) := record okM4 passed failed
  let okM5 ← checkEq "RFC3986.normalize preserves relative .."
    (Url.RFC3986.normalize "../a") "../a"
  (passed, failed) := record okM5 passed failed
  let okM6 ← checkEq "RFC3986.normalize strips leading-zero default port"
    (Url.RFC3986.normalize "http://example.com:080/a") "http://example.com/a"
  (passed, failed) := record okM6 passed failed

  pure (passed, failed)

end Test.MainSuite

/-- Unified test runner entry point returning exit code {lit}`0` iff all suites pass. -/
def main : IO UInt32 := do
  IO.println "=== 1. WHATWG URL Standard WPT Suite ==="
  let wptOk ← Test.WptRunner.runAllWpt

  IO.println "\n=== 2. RFC 3986 / RFC 3987 / referencing-suite ==="
  let (rfcPassed, rfcFailed) ← Test.Rfc3986Runner.run
  IO.println s!"RFC 3986 / RFC 3987 suite: {rfcPassed} passed, {rfcFailed} failed"

  IO.println "\n=== 3. Unit, Punycode RFC 3492, IP, Origin, JSON & Bridge Suite ==="
  let (unitPassed, unitFailed) ← Test.MainSuite.runUnitTests
  IO.println s!"Unit suite: {unitPassed} passed, {unitFailed} failed"

  let allOk := wptOk && rfcFailed == 0 && unitFailed == 0
  if allOk then
    IO.println "\nALL TEST SUITES PASSED."
    pure 0
  else
    IO.eprintln "\nONE OR MORE TEST SUITES FAILED."
    pure 1
