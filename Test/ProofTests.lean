import Lean
import Url
import Url.RFC3986

/-!
# Formal Proof Tests, Kernel Reduction Checks & Whole-Library Axiom Audit

This file is compiled as a Lean 4 library target ({lit}`lake -Kwfail=true build ProofTests`)
and independently replayed by {lit}`leanexport` + {lit}`leanchecker` so CI verifies at
compile time that:
1. Core WHATWG {name}`Url`, {name}`Url.Ipv4Addr`, {name}`Url.Ipv6Addr`, {name}`Url.Origin`,
   {module}`Url.Query`, and {module}`Url.RFC3986` theorems compose cleanly.
2. Fast kernel reduction ({lit}`by decide` and {lit}`rfl`) succeeds on {name}`Url.parse`,
   {name}`Url.join`, {name}`Url.makeRelative`, {name}`Url.origin`, {module}`Url.Query`,
   {module}`Url.Punycode`, {name}`Url.RFC3986.resolve`, {name}`Url.RFC3986.splitFragment`,
   {name}`Url.RFC3986.normalizeBase`, {name}`Url.RFC3986.isPlainNameFragment`,
   {name}`Url.RFC3986.parseStrict`, {name}`Url.RFC3986.parseIri`, and
   {name}`Url.RFC3986.Reference.ofUrl` / {name}`Url.RFC3986.Reference.toUrl`.
3. {lit}`#guard_msgs` pins {lit}`#print axioms` on headline theorems, and an exhaustive
   compile-time {name}`Lean.collectAxioms` environment audit verifies 100% of
   declarations across all 15 {lit}`Url` / {lit}`Url.*` modules and {lit}`ProofTests`
   use ONLY standard Lean 4 axioms ({name}`propext`, {name}`Classical.choice`,
   {name}`Quot.sound`) with zero {lit}`sorryAx`, custom axioms, {lit}`unsafe`,
   {lit}`@[extern]`, or {lit}`@[implemented_by]` escapes.
-/

namespace ProofTests

/-! ## 1. Kernel-Checked WHATWG {name}`Url` Reduction Tests -/

/-- Kernel check for {name}`Url.parse` normalizing scheme, host, default port, and dot segments. -/
theorem parse_https_normalized :
    (match Url.parse "HTTPS://ExAmPlE.COM:443/a/b/../c?k=v#sec" with
     | .ok u => some (u.href, u.origin.asciiSerialization, u.port)
     | .error _ => none) =
      some ("https://example.com/a/c?k=v#sec", "https://example.com", none) := by
  decide

/-- Kernel check for {name}`Url.join` relative resolution. -/
theorem join_relative_check :
    (match Url.parse "https://example.com/a/b/c?q=1" with
     | .ok base => (base.join "../d#frag").toOption.map Url.href
     | .error _ => none) =
      some "https://example.com/a/d#frag" := by
  decide

/-- Kernel check for {name}`Url.makeRelative` path computation. -/
theorem makeRelative_check :
    (match Url.parse "https://example.com/a/b/c", Url.parse "https://example.com/a/d/e?x=1#h" with
     | .ok b, .ok t => Url.makeRelative b t
     | _, _ => none) =
      some "../d/e?x=1#h" := by
  decide

/-- Kernel check for {name}`Url.origin` on {lit}`https:`, {lit}`blob:`, and {lit}`file:`. -/
theorem origin_checks :
    ((Url.parse "https://a.b:8443/x").toOption.map (fun u => u.origin.asciiSerialization) =
      some "https://a.b:8443") ∧
    ((Url.parse "blob:https://a.b/1").toOption.map
      (fun u => u.origin.asciiSerialization) = some "https://a.b") ∧
    ((Url.parse "file:///a").toOption.map (fun u => u.origin.asciiSerialization) =
      some "null") := by
  decide

/-- Kernel check for {module}`Url.Query` parsing, mutation, and serialization. -/
theorem query_checks :
    Url.Query.parse "a=1&b=hello+world&a=2" = [("a", "1"), ("b", "hello world"), ("a", "2")] ∧
    Url.Query.serialize [("a", "1"), ("b", "hello world")] = "a=1&b=hello+world" ∧
    Url.Query.get? (Url.Query.setPair [("a", "1"), ("b", "2"), ("a", "3")] "a" "9") "a" = some "9" := by
  decide

/-- Kernel check for RFC 3492 {module}`Url.Punycode` encoding and decoding. -/
theorem punycode_checks :
    (Url.Punycode.encode "bücher").toOption = some "bcher-kva" ∧
    (Url.Punycode.decode "bcher-kva").toOption = some "bücher" ∧
    (Url.Punycode.encodeLabel "münchen").toOption = some "xn--mnchen-3ya" := by
  decide

/-- Kernel check for {name}`Url.Ipv4Addr` and {name}`Url.Ipv6Addr` parsing and formatting. -/
theorem ipaddr_checks :
    ((Url.Ipv4Addr.parseStrict "192.0.2.1").toOption.map Url.Ipv4Addr.format = some "192.0.2.1") ∧
    ((Url.Ipv4Addr.parseWhatwg "0x7f.1").toOption.map Url.Ipv4Addr.format = some "127.0.0.1") ∧
    ((Url.Ipv6Addr.parse "2001:0db8:0000:0000::1").toOption.map Url.Ipv6Addr.format = some "2001:db8::1") := by
  decide

/-! ## 2. Kernel-Checked RFC 3986 / RFC 3987 & Bridge Reduction Tests -/

/-- Kernel reduction checks for {module}`Url.RFC3986` resolution, fragments, normalization, and percent-decoding. -/
theorem rfc3986_fast_kernel_checks :
    Url.RFC3986.resolve "http://a/b/c/d;p?q" "../g" = "http://a/b/g" ∧
    Url.RFC3986.resolve "http://a/b/c/d;p?q" "../../../../g" = "http://a/g" ∧
    Url.RFC3986.resolve "http://a/b/c/d;p?q" "http:g" = "http:g" ∧
    Url.RFC3986.splitFragment "https://example.com/s#/$defs/x" =
      ("https://example.com/s", some "/$defs/x") ∧
    Url.RFC3986.normalizeBase "hTtP://exAmpLe.com:80/a/b/../%7Efoo/%c2%b1#frag" =
      "http://example.com/a/~foo/%C2%B1" ∧
    Url.percentDecode "a%20b%C3%A9" = "a bé" ∧
    Url.RFC3986.isPlainNameFragment "anchor1" = true ∧
    Url.RFC3986.isPlainNameFragment "/ptr" = false := by
  decide

/-- Kernel reduction checks for strict RFC 3986 URI and RFC 3987 IRI parsers. -/
theorem rfc3986_strict_parser_checks :
    Url.RFC3986.isValidUri "https://example.com/a?b=1#c" = true ∧
    Url.RFC3986.isValidUri "//example.com/a" = false ∧
    Url.RFC3986.isValidReference "//[V1.fe]/p" = true ∧
    Url.RFC3986.isValidReference "1:b" = false ∧
    Url.RFC3986.isValidIri "http://ƒøø.ßår/?∂éœ=πîx#πîüx" = true ∧
    Url.RFC3986.isValidIri "http://ƒøø.ßår/󰀀" = false ∧
    Url.RFC3986.isValidIri "http://ƒøø.ßår/?q=󰀀" = true ∧
    Url.RFC3986.isValidIriReference "/âππ/𐌀" = true := by
  decide

/-- Kernel reduction check for {name}`Url` ↔ {name}`Url.RFC3986.Reference` conversion bridges. -/
theorem bridge_roundtrip_check :
    (let u : Url :=
      { scheme := "https"
        host := some (.domain "a.b")
        path := .segments ["c"]
        query := some "k=1"
        fragment := some "f" }
     let r := u.toRfc3986
     r.format == u.format && r.toUrl? == some u) = true := by
  decide

/-! ## 3. Formal Theorem Composition Smoke Tests -/

/-- Smoke test composing IPv4 bijection, WHATWG {name}`Url` laws, and RFC 3986 bridge theorem. -/
theorem theorem_composition_check (ip : Url.Ipv4Addr) (u : Url) :
    Url.Ipv4Addr.ofUInt32 ip.toUInt32 = ip ∧
    u.withoutFragment.withoutFragment = u.withoutFragment ∧
    u.format true = u.withoutFragment.format false ∧
    (Url.RFC3986.Reference.ofUrl u).format = u.format :=
  ⟨Url.Ipv4Addr.ofUInt32_toUInt32 ip,
   Url.withoutFragment_idempotent u,
   Url.format_excludeFragment_eq u,
   Url.RFC3986.format_ofUrl u⟩

/-! ## 4. Headline {lit}`#guard_msgs` Axiom Pins -/

/--
info: 'Url.Ipv4Addr.ofUInt32_toUInt32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.Ipv4Addr.ofUInt32_toUInt32

/--
info: 'Url.Ipv4Addr.toUInt32_ofUInt32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.Ipv4Addr.toUInt32_ofUInt32

/--
info: 'Url.Ipv4Addr.parseStrict_format' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.Ipv4Addr.parseStrict_format

/--
info: 'Url.percentDecodeBytes_percentEncodeByte' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.percentDecodeBytes_percentEncodeByte

/--
info: 'Url.utf8DecodeLossy_utf8EncodeChar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.utf8DecodeLossy_utf8EncodeChar

/--
info: 'Url.WorkingUrl.toUrl_ofUrl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.WorkingUrl.toUrl_ofUrl

/--
info: 'Url.RFC3986.format_parse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.RFC3986.format_parse

/--
info: 'Url.RFC3986.removeDotSegments_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.RFC3986.removeDotSegments_idempotent

/--
info: 'Url.RFC3986.normalizeReference_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.RFC3986.normalizeReference_idempotent

/--
info: 'Url.RFC3986.normalizeBase_no_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.RFC3986.normalizeBase_no_hash

/--
info: 'Url.RFC3986.stripFragment_normalizeBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.RFC3986.stripFragment_normalizeBase

/--
info: 'Url.RFC3986.parseStrict_implies_parseIriReference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.RFC3986.parseStrict_implies_parseIriReference

/--
info: 'Url.RFC3986.format_ofUrl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Url.RFC3986.format_ofUrl

/-! ## 5. Whole-Library Compile-Time {name}`Lean.collectAxioms` Audit -/

-- Exhaustive compile-time environment audit: inspects EVERY declaration (including private
-- helpers via `env.setExporting false`) across all 15 expected `Url` / `Url.*` modules AND
-- `ProofTests` itself using `Lean.collectAxioms`, verifying:
--   1. All 15 expected library modules are loaded and accounted for.
--   2. Every constant in `moduleData[i].constNames`, `extraConstNames`, `map₁`, and `map₂`
--      is present in `envAll` (never silently skipped), including `_root_.Url` and `Url.toRfc3986`.
--   3. Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are ever used.
--   4. Zero custom axioms, opaque constants, `unsafe`, `@[extern]`, or `@[implemented_by]`
--      declarations exist (outside Lean's compiler-generated `<Inductive>.ctorIdx` helpers).
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let envAll := env.setExporting false
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let expectedMods : Array Name := #[
    `Url,
    `Url.Error,
    `Url.Percent,
    `Url.IpAddr,
    `Url.Punycode,
    `Url.Host,
    `Url.Origin,
    `Url.Query,
    `Url.Basic,
    `Url.Proofs,
    `Url.RFC3986,
    `Url.RFC3986.Basic,
    `Url.RFC3986.Normalize,
    `Url.RFC3986.Resolve,
    `Url.RFC3986.Proofs
  ]
  let mut failures : Array String := #[]
  let mut targetModIdxs : Std.HashSet Nat := {}
  for expMod in expectedMods do
    let mut found : Option Nat := none
    for i in [:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == expMod then
        found := some i
    match found with
    | some idx => targetModIdxs := targetModIdxs.insert idx
    | none => failures := failures.push s!"expected library module missing from environment: {expMod}"
  let isAutoCtorIdx (n : Name) : Bool :=
    match n with
    | .str ind "ctorIdx" =>
        match envAll.find? ind with | some (.inductInfo _) => true | _ => false
    | _ => false
  let isAutoCtorIdxImpl (n : Name) : Bool :=
    match n with
    | .str (.str ind "ctorIdx") "_impl" =>
        match envAll.find? ind with | some (.inductInfo _) => true | _ => false
    | _ => false
  let checkDeclMeta (declName : Name) (cinfo : ConstantInfo) : Array String :=
    let errs : Array String := #[]
    let errs := if cinfo matches .axiomInfo _ then
      errs.push s!"custom axiom declaration: {declName}"
    else errs
    let errs := if cinfo matches .opaqueInfo _ then
      errs.push s!"unexpected opaque declaration: {declName}"
    else errs
    let errs := if cinfo.isUnsafe && !(isAutoCtorIdx declName || isAutoCtorIdxImpl declName) then
      errs.push s!"unexpected unsafe declaration: {declName}"
    else errs
    let errs := if Lean.isExtern envAll declName then
      errs.push s!"unexpected @[extern] declaration: {declName}"
    else errs
    match Lean.Compiler.getImplementedBy? envAll declName with
    | some impl =>
      if !(isAutoCtorIdx declName && impl == .str declName "_impl") then
        errs.push s!"unexpected @[implemented_by]: {declName} -> {impl}"
      else errs
    | none => errs
  -- Verify no constant in `constNames` is missing from `envAll`, and every `extraConstNames`
  -- entry is accounted for either in `envAll` or as a non-extern compiler IR declaration.
  for idx in targetModIdxs do
    let mdata := env.header.moduleData[idx]!
    for declName in mdata.constNames do
      if (envAll.find? declName).isNone then
        failures := failures.push s!"missing module constant in envAll: {declName}"
    for declName in mdata.extraConstNames do
      match envAll.find? declName with
      | some _ => pure ()
      | none =>
        match Lean.IR.findEnvDecl envAll declName with
        | some (.fdecl ..) => pure ()
        | some _ =>
          failures := failures.push s!"unexpected non-fdecl IR extra constant: {declName}"
        | none =>
          failures := failures.push s!"missing extra module constant in envAll and IR: {declName}"
  -- Collect every declaration owned by the 15 target modules from `envAll.constants.map₁`,
  -- plus every declaration defined in `ProofTests` from `envAll.constants.map₂`.
  let mut allDecls : Array Name := #[]
  let mut declSet : NameSet := {}
  for (declName, cinfo) in envAll.constants.map₁ do
    match envAll.getModuleIdxFor? declName with
    | some modIdx =>
      if targetModIdxs.contains modIdx.toNat then
        allDecls := allDecls.push declName
        declSet := declSet.insert declName
        failures := failures ++ checkDeclMeta declName cinfo
    | none => pure ()
  for (declName, cinfo) in envAll.constants.map₂ do
    allDecls := allDecls.push declName
    declSet := declSet.insert declName
    failures := failures ++ checkDeclMeta declName cinfo
  -- Sanity-check that key root & bridge declarations were audited
  for sentinel in #[``_root_.Url, ``Url.toRfc3986] do
    if !declSet.contains sentinel then
      failures := failures.push s!"sentinel declaration missing from audit set: {sentinel}"
  -- Run `Lean.collectAxioms` once over every audited declaration
  for declName in allDecls do
    let axs ← Lean.collectAxioms declName
    let extra := axs.filter (!allowed.contains ·)
    if !extra.isEmpty then
      failures := failures.push s!"collectAxioms({declName}) non-standard axioms: {extra.toList}"
  if targetModIdxs.size != expectedMods.size || allDecls.size < 400 then
    throwError m!"whole-library audit covered unexpectedly few targets: {targetModIdxs.size}/{expectedMods.size} modules, {allDecls.size} declarations"
  if !failures.isEmpty then
    throwError m!"whole-library audit failed with {failures.size} issue(s):\n{"\n".intercalate (failures[:25].toArray.toList)}"

end ProofTests
