import Lean.Data.Json
import Url.Basic

namespace Test.WptRunner

open Lean

/-- Summary statistics for a WPT test suite run. -/
structure SuiteStats where
  /-- Number of test cases that passed. -/
  passed : Nat := 0
  /-- Number of test cases explicitly skipped (e.g., UTS #46 IDNA cases). -/
  skipped : Nat := 0
  /-- Number of test cases that failed. -/
  failed : Nat := 0
  /-- Failure diagnostic messages. -/
  failures : Array String := #[]
  /-- Breakdown of skipped test counts by category. -/
  skipReasons : Array (String × Nat) := #[]
  deriving Repr

/-- Record a skip reason count into {lit}`skipReasons`. -/
def recordSkipReason (reasons : Array (String × Nat)) (reason : String) : Array (String × Nat) :=
  match reasons.findIdx? (fun p => p.1 == reason) with
  | some idx =>
    let (k, n) := reasons[idx]!
    reasons.set! idx (k, n + 1)
  | none =>
    reasons.push (reason, 1)

/-- Retrieve a WHATWG URL getter attribute value by name. -/
def getUrlAttr (u : Url) (attr : String) : Option String :=
  match attr with
  | "href" => some u.href
  | "origin" => some u.origin.asciiSerialization
  | "protocol" => some u.protocol
  | "username" => some u.username
  | "password" => some u.password
  | "host" => some u.hostAndPort
  | "hostname" => some u.hostname
  | "port" => some u.portStr
  | "pathname" => some u.pathname
  | "search" => some u.search
  | "searchParams" => some (Url.Query.serialize u.queryPairs)
  | "hash" => some u.hash
  | _ => none

/-- Apply a WHATWG URL setter attribute by name. -/
def applyUrlSetter (u : Url) (attr : String) (val : String) : Url :=
  match attr with
  | "protocol" => u.setProtocol val
  | "username" => u.setUsernameWhatwg val
  | "password" => u.setPasswordWhatwg val
  | "host" => u.setHostWhatwg val
  | "hostname" => u.setHostnameWhatwg val
  | "port" => u.setPortWhatwg val
  | "pathname" => u.setPathname val
  | "search" => u.setSearch val
  | "hash" => u.setHash val
  | "href" =>
    match Url.parse val with
    | .ok u' => u'
    | .error _ => u
  | _ => u

/-- Classify a decoded domain code point if it requires full UTS #46 IDNA mapping or
disallowed-code-point validation (deferred to external IDNA support). -/
def classifyUts46CodePoint (c : Char) : Option String :=
  let n := c.toNat
  if n == 0x00AD || n == 0x200B || n == 0x2060 || n == 0xFEFF then
    some "UTS #46 ignored code points (U+00AD, U+200B, U+2060, U+FEFF)"
  else if n == 0x00A0 || n == 0x3000 then
    some "UTS #46 non-ASCII whitespace mapping (U+00A0, U+3000)"
  else if 0xFF01 ≤ n && n ≤ 0xFF5E then
    some "UTS #46 fullwidth ASCII NFKC mapping (U+FF01..U+FF5E)"
  else if 0x1D400 ≤ n && n ≤ 0x1D7FF then
    some "UTS #46 mathematical alphanumeric NFKC mapping (U+1D400..U+1D7FF)"
  else
    none

/-- Return the first UTS #46 skip category triggered by a percent-decoded special-scheme host. -/
def classifyUts46Host (rawHost : String) : Option String :=
  let decoded := Url.percentDecodeLossy rawHost
  decoded.toList.findSome? classifyUts46CodePoint

/-- Extract the raw host substring from a special-scheme URL input string for UTS #46
classification (returns {lit}`none` for non-special schemes or relative references). -/
def extractSpecialRawHost (input : String) : Option String :=
  let cleaned := Url.removeAsciiTabAndNewline (Url.trimC0ControlAndSpace input.toList)
  let rec splitScheme (acc : List Char) : List Char → Option (String × List Char)
    | [] => none
    | ':' :: rest => some (Url.toAsciiLower (String.ofList acc.reverse), rest)
    | c :: rest =>
      if Url.isAsciiAlphanum c || c == '+' || c == '-' || c == '.' then
        splitScheme (c :: acc) rest
      else
        none
  match splitScheme [] cleaned with
  | none => none
  | some (scheme, afterColon) =>
    if !Url.isSpecialScheme scheme then
      none
    else
      let afterSlashes :=
        match afterColon with
        | '/' :: '/' :: rest => rest
        | '\\' :: '\\' :: rest => rest
        | _ => []
      if afterSlashes.isEmpty then
        none
      else
        let authority := afterSlashes.takeWhile (fun c =>
          c != '/' && c != '\\' && c != '?' && c != '#')
        -- Strip any userinfo ending at the last '@'
        let hostPort :=
          match authority.reverse.span (· != '@') with
          | (afterAtRev, '@' :: _) => afterAtRev.reverse
          | _ => authority
        -- Strip optional port starting at ':' outside brackets
        let rec takeHost (inBrackets : Bool) (acc : List Char) : List Char → String
          | [] => String.ofList acc.reverse
          | '[' :: rest => takeHost true ('[' :: acc) rest
          | ']' :: rest => takeHost false (']' :: acc) rest
          | ':' :: rest =>
            if inBrackets then takeHost inBrackets (':' :: acc) rest
            else String.ofList acc.reverse
          | c :: rest => takeHost inBrackets (c :: acc) rest
        some (takeHost false [] hostPort)

/-- Return an optional UTS #46 skip category for a {lit}`urltestdata.json` case.
Only skips special-scheme hosts whose percent-decoded code points rely on UTS #46
IDNA mapping/disallowed-code-point tables deferred to external IDNA support. -/
def urlTestSkipReason (input : String) (_base : Option String) (_expectedHref : Option String)
    (_expectFailure : Bool) : Option String :=
  match extractSpecialRawHost input with
  | some rawHost => classifyUts46Host rawHost
  | none => none

/-- Return an optional UTS #46 skip category for a {lit}`setters_tests.json` case.
Only skips {lit}`host`/{lit}`hostname` setters on special-scheme URLs whose new value
relies on UTS #46 IDNA mapping/disallowed-code-point tables. -/
def setterSkipReason (attr : String) (href : String) (newVal : String) : Option String :=
  if attr == "host" || attr == "hostname" then
    match Url.parse href with
    | .ok u =>
      if Url.isSpecialScheme u.scheme then
        let cleaned := Url.removeAsciiTabAndNewline newVal.toList
        let hostPart := cleaned.takeWhile (fun c =>
          c != '/' && c != '\\' && c != '?' && c != '#' && c != ':')
        classifyUts46Host (String.ofList hostPart)
      else
        none
    | .error _ => none
  else
    none

/-- Helper to extract an optional string field from a JSON object. -/
def getOptStr (j : Json) (field : String) : Option String :=
  match j.getObjVal? field with
  | .ok (.str s) => some s
  | _ => none

/-- Helper to extract an optional boolean field from a JSON object. -/
def getOptBool (j : Json) (field : String) : Bool :=
  match j.getObjVal? field with
  | .ok (.bool b) => b
  | _ => false

/-- Run all test cases from a WPT {lit}`urltestdata.json` fixture file. -/
def runUrlTestData (path : System.FilePath) : IO SuiteStats := do
  let content ← IO.FS.readFile path
  match Json.parse content with
  | .error e =>
    throw <| IO.userError s!"Failed to parse {path}: {e}"
  | .ok (.arr items) =>
    let mut stats : SuiteStats := {}
    let mut caseIdx : Nat := 0
    for item in items do
      match item with
      | .str _ => pure ()
      | .obj _ =>
        caseIdx := caseIdx + 1
        let input := (getOptStr item "input").getD ""
        let base := getOptStr item "base"
        let expectFailure := getOptBool item "failure"
        let expectedHref := getOptStr item "href"
        match urlTestSkipReason input base expectedHref expectFailure with
        | some reason =>
          stats := { stats with
            skipped := stats.skipped + 1
            skipReasons := recordSkipReason stats.skipReasons reason }
        | none =>
          let parseRes : Except Url.ParseError Url :=
            match base with
            | some b => Url.parseWithBaseStr b input
            | none => Url.parse input
          if expectFailure then
            match parseRes with
            | .error _ =>
              stats := { stats with passed := stats.passed + 1 }
            | .ok u =>
              let msg :=
                s!"[urltestdata #{caseIdx}] expected failure for input={repr input} base={repr base}, got {repr u.href}"
              stats := { stats with
                failed := stats.failed + 1
                failures := stats.failures.push msg }
          else
            match parseRes with
            | .error e =>
              let msg :=
                s!"[urltestdata #{caseIdx}] unexpected error {e} for input={repr input} base={repr base} (expected href={repr expectedHref})"
              stats := { stats with
                failed := stats.failed + 1
                failures := stats.failures.push msg }
            | .ok u =>
              let attrs := [
                "href", "origin", "protocol", "username", "password",
                "host", "hostname", "port", "pathname", "search", "searchParams", "hash"
              ]
              let mut mismatches : Array String := #[]
              for attr in attrs do
                match getOptStr item attr with
                | some expected =>
                  let actual := (getUrlAttr u attr).getD "<unknown>"
                  if actual != expected then
                    mismatches := mismatches.push
                      s!"{attr}: expected {repr expected}, got {repr actual}"
                | none => pure ()
              if mismatches.isEmpty then
                stats := { stats with passed := stats.passed + 1 }
              else
                let detail := String.intercalate "; " mismatches.toList
                let msg :=
                  s!"[urltestdata #{caseIdx}] mismatch for input={repr input} base={repr base}: {detail}"
                stats := { stats with
                  failed := stats.failed + 1
                  failures := stats.failures.push msg }
      | _ => pure ()
    return stats
  | .ok _ =>
    throw <| IO.userError s!"Expected JSON array in {path}"

/-- Run all test cases from a WPT {lit}`setters_tests.json` fixture file. -/
def runSettersTests (path : System.FilePath) : IO SuiteStats := do
  let content ← IO.FS.readFile path
  match Json.parse content with
  | .error e =>
    throw <| IO.userError s!"Failed to parse {path}: {e}"
  | .ok (.obj obj) =>
    let mut stats : SuiteStats := {}
    let setterKeys := [
      "protocol", "username", "password", "host", "hostname",
      "port", "pathname", "search", "hash", "href"
    ]
    for attr in setterKeys do
      match obj.get? attr with
      | some (.arr cases) =>
        let mut idx : Nat := 0
        for tc in cases do
          idx := idx + 1
          let hrefStr := (getOptStr tc "href").getD ""
          let newVal := (getOptStr tc "new_value").getD ""
          match setterSkipReason attr hrefStr newVal with
          | some reason =>
            stats := { stats with
              skipped := stats.skipped + 1
              skipReasons := recordSkipReason stats.skipReasons reason }
          | none =>
            match Url.parse hrefStr with
            | .error e =>
              let msg :=
                s!"[setters.{attr} #{idx}] failed to parse initial href={repr hrefStr}: {e}"
              stats := { stats with
                failed := stats.failed + 1
                failures := stats.failures.push msg }
            | .ok u0 =>
              let u1 := applyUrlSetter u0 attr newVal
              match tc.getObjVal? "expected" with
              | .ok (.obj expObj) =>
                let mut mismatches : Array String := #[]
                for (k, v) in expObj.toList do
                  match v with
                  | .str expected =>
                    let actual := (getUrlAttr u1 k).getD "<unknown>"
                    if actual != expected then
                      mismatches := mismatches.push
                        s!"{k}: expected {repr expected}, got {repr actual}"
                  | _ => pure ()
                if mismatches.isEmpty then
                  stats := { stats with passed := stats.passed + 1 }
                else
                  let detail := String.intercalate "; " mismatches.toList
                  let msg :=
                    s!"[setters.{attr} #{idx}] href={repr hrefStr} new_value={repr newVal}: {detail}"
                  stats := { stats with
                    failed := stats.failed + 1
                    failures := stats.failures.push msg }
              | _ =>
                let msg := s!"[setters.{attr} #{idx}] missing expected object"
                stats := { stats with
                  failed := stats.failed + 1
                  failures := stats.failures.push msg }
      | _ => pure ()
    return stats
  | .ok _ =>
    throw <| IO.userError s!"Expected JSON object in {path}"

/-- Print a summary of a {name}`SuiteStats` result. -/
def printSuiteStats (name : String) (stats : SuiteStats) (maxFailures : Nat := 100) : IO Unit := do
  let total := stats.passed + stats.skipped + stats.failed
  IO.println s!"{name}: {stats.passed} passed, {stats.skipped} skipped, {stats.failed} failed (total {total})"
  if !stats.skipReasons.isEmpty then
    IO.println "  Skip categories:"
    for (reason, count) in stats.skipReasons do
      IO.println s!"    - {reason}: {count}"
  let shown := stats.failures.toList.take maxFailures
  for f in shown do
    IO.println s!"  FAIL: {f}"
  if stats.failures.size > maxFailures then
    IO.println s!"  ... and {stats.failures.size - maxFailures} more failures"

/-- Run both WPT suites and return {lit}`true` iff zero non-skipped failures occurred. -/
def runAllWpt (wptDir : System.FilePath := "Test/fixtures/wpt") (maxFailures : Nat := 200) : IO Bool := do
  let urlStats ← runUrlTestData (wptDir / "urltestdata.json")
  printSuiteStats "WPT urltestdata.json" urlStats maxFailures
  let setterStats ← runSettersTests (wptDir / "setters_tests.json")
  printSuiteStats "WPT setters_tests.json" setterStats maxFailures
  return urlStats.failed == 0 && setterStats.failed == 0

end Test.WptRunner
