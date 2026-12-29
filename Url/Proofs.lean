module

public import Url.Basic

@[expose] public section

namespace Url

/-!
# Formal Properties of WHATWG {lit}`Url`, IP Addresses, Percent-Encoding, Punycode & Queries

Machine-checked theorems establishing IPv4 / {name}`UInt32` bijection, IPv4
format/parse round-tripping, IPv6 array round-tripping, hexadecimal nibble
round-tripping, WHATWG §1.3 {name}`EncodeSet` hierarchy, percent-encode/decode
and UTF-8 round-trips, RFC 3492 Punycode invariants, ASCII lowercasing
idempotence, security origin properties, query-pair laws, working-state
round-tripping, and WHATWG {name}`Url` structural and mutation laws.
-/

/-!
## IPv4 & IPv6 Address Invariants
-/

private theorem bv8_getLsbD_ge (x : BitVec 8) {k : Nat} (hk : 8 ≤ k) :
    x.getLsbD k = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hk))

/-- Converting an {name}`Ipv4Addr` to {name}`UInt32` and back recovers the exact address. -/
theorem Ipv4Addr.ofUInt32_toUInt32 (ip : Ipv4Addr) :
    Ipv4Addr.ofUInt32 ip.toUInt32 = ip := by
  rcases ip with ⟨a, b, c, d⟩
  unfold Ipv4Addr.ofUInt32 Ipv4Addr.toUInt32
  ext1
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth]
    have hlt32 : 24 + i < 32 := by omega
    have hge24 : ¬ (24 + i < 24) := by omega
    have hsub : 24 + i - 24 = i := by omega
    have hb : b.toBitVec.getLsbD (24 + i - 16) = false := bv8_getLsbD_ge _ (by omega)
    have hc : c.toBitVec.getLsbD (24 + i - 8) = false := bv8_getLsbD_ge _ (by omega)
    have hd : d.toBitVec.getLsbD (24 + i) = false := bv8_getLsbD_ge _ (by omega)
    simp [hi, hlt32, hge24, hsub, hb, hc, hd]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth]
    have hlt32 : 16 + i < 32 := by omega
    have hlt24 : 16 + i < 24 := by omega
    have hge16 : ¬ (16 + i < 16) := by omega
    have hsub : 16 + i - 16 = i := by omega
    have hc : c.toBitVec.getLsbD (16 + i - 8) = false := bv8_getLsbD_ge _ (by omega)
    have hd : d.toBitVec.getLsbD (16 + i) = false := bv8_getLsbD_ge _ (by omega)
    simp [hi, hlt32, hlt24, hge16, hsub, hc, hd]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth]
    have hlt32 : 8 + i < 32 := by omega
    have hlt24 : 8 + i < 24 := by omega
    have hlt16 : 8 + i < 16 := by omega
    have hge8 : ¬ (8 + i < 8) := by omega
    have hsub : 8 + i - 8 = i := by omega
    simp [hi, hlt32, hlt24, hlt16, hge8, hsub]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, BitVec.getLsbD_setWidth]
    have hlt32 : i < 32 := by omega
    have hlt24 : i < 24 := by omega
    have hlt16 : i < 16 := by omega
    simp [hi, hlt32, hlt24, hlt16]

/-- Constructing an {name}`Ipv4Addr` from a {name}`UInt32` and converting back recovers the exact integer. -/
theorem Ipv4Addr.toUInt32_ofUInt32 (n : UInt32) :
    (Ipv4Addr.ofUInt32 n).toUInt32 = n := by
  unfold Ipv4Addr.ofUInt32 Ipv4Addr.toUInt32
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight]
  by_cases h1 : i < 8
  · have hlt16 : i < 16 := by omega
    have hlt24 : i < 24 := by omega
    simp [hi, h1, hlt16, hlt24]
  · by_cases h2 : i < 16
    · have hlt24 : i < 24 := by omega
      have h8lt : i - 8 < 8 := by omega
      have hadd : 8 + (i - 8) = i := by omega
      simp [hi, h1, h2, hlt24, h8lt, hadd]
    · by_cases h3 : i < 24
      · have h16lt : i - 16 < 8 := by omega
        have h8not : ¬ (i - 8 < 8) := by omega
        have hadd : 16 + (i - 16) = i := by omega
        simp [hi, h1, h2, h3, h16lt, h8not, hadd]
      · have h24lt : i - 24 < 8 := by omega
        have h16not : ¬ (i - 16 < 8) := by omega
        have h8not : ¬ (i - 8 < 8) := by omega
        have hadd : 24 + (i - 24) = i := by omega
        simp [hi, h1, h2, h3, h24lt, h16not, h8not, hadd]

private theorem splitOnChar_go_append_no_sep (sep : Char) (cur : List Char) (acc : List String)
    (xs rest : List Char) (hno : sep ∉ xs) :
    splitOnChar.go sep cur acc (xs ++ rest) =
      splitOnChar.go sep (xs.reverse ++ cur) acc rest := by
  induction xs generalizing cur with
  | nil => rfl
  | cons c cs ih =>
    have hc : c ≠ sep := fun h => hno (h ▸ List.mem_cons_self)
    have hcs : sep ∉ cs := fun h => hno (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, splitOnChar.go, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
    rw [ih (c :: cur) hcs]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitOnChar_join4 {s0 s1 s2 s3 : String}
    (h0 : '.' ∉ s0.toList) (h1 : '.' ∉ s1.toList)
    (h2 : '.' ∉ s2.toList) (h3 : '.' ∉ s3.toList) :
    splitOnChar (s0 ++ "." ++ s1 ++ "." ++ s2 ++ "." ++ s3) '.' = [s0, s1, s2, s3] := by
  unfold splitOnChar
  have hlist : (s0 ++ "." ++ s1 ++ "." ++ s2 ++ "." ++ s3).toList =
      s0.toList ++ '.' :: (s1.toList ++ '.' :: (s2.toList ++ '.' :: s3.toList)) := by
    simp [String.toList_append, List.append_assoc]
  rw [hlist]
  rw [splitOnChar_go_append_no_sep '.' [] [] s0.toList _ h0]
  simp only [splitOnChar.go, beq_self_eq_true, ↓reduceIte, List.append_nil, List.reverse_reverse,
    String.ofList_toList]
  rw [splitOnChar_go_append_no_sep '.' [] [s0] s1.toList _ h1]
  simp only [splitOnChar.go, beq_self_eq_true, ↓reduceIte, List.append_nil, List.reverse_reverse,
    String.ofList_toList]
  rw [splitOnChar_go_append_no_sep '.' [] [s1, s0] s2.toList _ h2]
  simp only [splitOnChar.go, beq_self_eq_true, ↓reduceIte, List.append_nil, List.reverse_reverse,
    String.ofList_toList]
  have h3' : s3.toList = s3.toList ++ [] := (List.append_nil _).symm
  rw [h3']
  rw [splitOnChar_go_append_no_sep '.' [] [s2, s1, s0] s3.toList [] h3]
  simp [splitOnChar.go, List.reverse_reverse, String.ofList_toList]

private theorem digitChar_props {d : Nat} (hd : d < 10) :
    isAsciiDigit (Char.ofNat ('0'.toNat + d)) = true ∧
    (Char.ofNat ('0'.toNat + d)).toNat - '0'.toNat = d ∧
    Char.ofNat ('0'.toNat + d) ≠ '.' ∧
    (d > 0 → Char.ofNat ('0'.toNat + d) ≠ '0') := by
  match d, hd with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide
  | 8, _ => decide
  | 9, _ => decide
  | d + 10, hd => omega

private theorem parseStrictOctet_of_digits (cs : List Char)
    (hne : cs ≠ []) (hno0 : cs.head? ≠ some '0') (hlen : cs.length ≤ 3) :
    Ipv4Addr.parseStrictOctet (String.ofList cs) = Ipv4Addr.parseStrictOctet.go 0 cs := by
  unfold Ipv4Addr.parseStrictOctet
  rw [String.toList_ofList]
  cases cs with
  | nil => exact absurd rfl hne
  | cons c rest =>
    have hc0 : c ≠ '0' := fun h => hno0 (by simp [h])
    cases rest with
    | nil =>
      split
      · contradiction
      · rename_i heq; exact absurd (List.cons.inj heq).1 hc0
      · rename_i heq; exact absurd (List.cons.inj heq).1 hc0
      · simp
    | cons c2 t =>
      split
      · contradiction
      · rename_i heq; simp at heq
      · rename_i heq; exact absurd (List.cons.inj heq).1 hc0
      · have hle : ¬ ((c :: c2 :: t).length > 3) := by omega
        simp only [hle, ↓reduceIte]

private theorem natToDecString_u8_props (b : UInt8) :
    '.' ∉ (natToDecString b.toNat).toList ∧
    Ipv4Addr.parseStrictOctet (natToDecString b.toNat) = some b := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  have hb_eq : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  by_cases h0 : b.toNat = 0
  · have hb0 : b = 0 := UInt8.toNat_inj.mp h0
    subst hb0
    decide
  · have hpos : 0 < b.toNat := by omega
    by_cases h1 : b.toNat < 10
    · have hstr : natToDecString b.toNat = String.ofList [Char.ofNat ('0'.toNat + b.toNat)] := by
        unfold natToDecString
        have hne0 : (b.toNat == 0) = false := beq_false_of_ne h0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        have hstep : ∃ f, b.toNat = f + 1 := ⟨b.toNat - 1, by omega⟩
        rcases hstep with ⟨f, hf⟩
        rw [hf]
        unfold natToDecString.go
        have hf1 : (f + 1 == 0) = false := beq_false_of_ne (by omega)
        have hdiv' : (f + 1) / 10 = 0 := by omega
        have hmod' : (f + 1) % 10 = f + 1 := by omega
        simp only [hf1, Bool.false_eq_true, ↓reduceIte, hdiv', hmod']
        cases f with
        | zero => rfl
        | succ f' => simp [natToDecString.go]
      rw [hstr]
      have ⟨hdig, hval, hndot, hnz⟩ := digitChar_props h1
      have hneZero : Char.ofNat ('0'.toNat + b.toNat) ≠ '0' := hnz hpos
      constructor
      · rw [String.toList_ofList, List.mem_singleton]
        exact hndot.symm
      · rw [parseStrictOctet_of_digits _ (by simp) (by simpa using hneZero) (by simp)]
        simp only [Ipv4Addr.parseStrictOctet.go, hdig, ↓reduceIte, hval, Nat.zero_mul, Nat.zero_add]
        have hle255 : b.toNat ≤ 255 := by omega
        simp [hle255, hb_eq]
    · by_cases h2 : b.toNat < 100
      · let d1 := b.toNat / 10
        let d0 := b.toNat % 10
        have hd1lt : d1 < 10 := by omega
        have hd1pos : 0 < d1 := by omega
        have hd0lt : d0 < 10 := by omega
        have hstr : natToDecString b.toNat =
            String.ofList [Char.ofNat ('0'.toNat + d1), Char.ofNat ('0'.toNat + d0)] := by
          unfold natToDecString
          have hne0 : (b.toNat == 0) = false := beq_false_of_ne h0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte]
          have hge2 : ∃ f, b.toNat = f + 2 := ⟨b.toNat - 2, by omega⟩
          rcases hge2 with ⟨f, hf⟩
          rw [hf]
          unfold natToDecString.go
          have h1' : (f + 2 == 0) = false := beq_false_of_ne (by omega)
          simp only [h1', Bool.false_eq_true, ↓reduceIte]
          unfold natToDecString.go
          have hdiv1 : (f + 2) / 10 ≠ 0 := by omega
          have h2' : ((f + 2) / 10 == 0) = false := beq_false_of_ne hdiv1
          have hdiv2 : (f + 2) / 10 / 10 = 0 := by omega
          have hmod1 : (f + 2) / 10 % 10 = (f + 2) / 10 := by omega
          simp only [h2', Bool.false_eq_true, ↓reduceIte, hdiv2, hmod1]
          have hfpos : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
          rcases hfpos with ⟨g, rfl⟩
          simp only [natToDecString.go, beq_self_eq_true, ↓reduceIte]
          have hd1eq : d1 = (g + 1 + 2) / 10 := by omega
          have hd0eq : d0 = (g + 1 + 2) % 10 := by omega
          rw [hd1eq, hd0eq]
        rw [hstr]
        have ⟨hdig1, hval1, hndot1, hnz1⟩ := digitChar_props hd1lt
        have ⟨hdig0, hval0, hndot0, _⟩ := digitChar_props hd0lt
        have hneZero1 : Char.ofNat ('0'.toNat + d1) ≠ '0' := hnz1 hd1pos
        constructor
        · rw [String.toList_ofList]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hndot1.symm, hndot0.symm⟩
        · rw [parseStrictOctet_of_digits _ (by simp) (by simpa using hneZero1) (by simp)]
          simp only [Ipv4Addr.parseStrictOctet.go, hdig1, hdig0, ↓reduceIte, hval1, hval0,
            Nat.zero_mul, Nat.zero_add]
          have hrecon : d1 * 10 + d0 = b.toNat := by omega
          have hle255 : b.toNat ≤ 255 := by omega
          rw [hrecon]
          simp [hle255, hb_eq]
      · let d2 := b.toNat / 100
        let d1 := (b.toNat / 10) % 10
        let d0 := b.toNat % 10
        have hd2lt : d2 < 10 := by omega
        have hd2pos : 0 < d2 := by omega
        have hd1lt : d1 < 10 := by omega
        have hd0lt : d0 < 10 := by omega
        have hstr : natToDecString b.toNat =
            String.ofList [Char.ofNat ('0'.toNat + d2), Char.ofNat ('0'.toNat + d1),
              Char.ofNat ('0'.toNat + d0)] := by
          unfold natToDecString
          have hne0 : (b.toNat == 0) = false := beq_false_of_ne h0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte]
          have hge3 : ∃ f, b.toNat = f + 3 := ⟨b.toNat - 3, by omega⟩
          rcases hge3 with ⟨f, hf⟩
          rw [hf]
          unfold natToDecString.go
          have h1' : (f + 3 == 0) = false := beq_false_of_ne (by omega)
          simp only [h1', Bool.false_eq_true, ↓reduceIte]
          unfold natToDecString.go
          have hdiv1 : (f + 3) / 10 ≠ 0 := by omega
          have h2' : ((f + 3) / 10 == 0) = false := beq_false_of_ne hdiv1
          simp only [h2', Bool.false_eq_true, ↓reduceIte]
          unfold natToDecString.go
          have hdiv2 : (f + 3) / 10 / 10 ≠ 0 := by omega
          have h3' : ((f + 3) / 10 / 10 == 0) = false := beq_false_of_ne hdiv2
          have hdiv3 : (f + 3) / 10 / 10 / 10 = 0 := by omega
          have hmod2 : (f + 3) / 10 / 10 % 10 = (f + 3) / 10 / 10 := by omega
          simp only [h3', Bool.false_eq_true, ↓reduceIte, hdiv3, hmod2]
          have hfpos : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
          rcases hfpos with ⟨g, rfl⟩
          simp only [natToDecString.go, beq_self_eq_true, ↓reduceIte]
          have hd2eq : d2 = (g + 1 + 3) / 10 / 10 := by omega
          have hd1eq : d1 = (g + 1 + 3) / 10 % 10 := by omega
          have hd0eq : d0 = (g + 1 + 3) % 10 := by omega
          rw [hd2eq, hd1eq, hd0eq]
        rw [hstr]
        have ⟨hdig2, hval2, hndot2, hnz2⟩ := digitChar_props hd2lt
        have ⟨hdig1, hval1, hndot1, _⟩ := digitChar_props hd1lt
        have ⟨hdig0, hval0, hndot0, _⟩ := digitChar_props hd0lt
        have hneZero2 : Char.ofNat ('0'.toNat + d2) ≠ '0' := hnz2 hd2pos
        constructor
        · rw [String.toList_ofList]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hndot2.symm, hndot1.symm, hndot0.symm⟩
        · rw [parseStrictOctet_of_digits _ (by simp) (by simpa using hneZero2) (by simp)]
          simp only [Ipv4Addr.parseStrictOctet.go, hdig2, hdig1, hdig0, ↓reduceIte,
            hval2, hval1, hval0, Nat.zero_mul, Nat.zero_add]
          have hrecon : (d2 * 10 + d1) * 10 + d0 = b.toNat := by omega
          have hle255 : b.toNat ≤ 255 := by omega
          rw [hrecon]
          simp [hle255, hb_eq]

/-- Strictly parsing a formatted {name}`Ipv4Addr` always recovers the exact address. -/
theorem Ipv4Addr.parseStrict_format (ip : Ipv4Addr) :
    Ipv4Addr.parseStrict ip.format = .ok ip := by
  rcases ip with ⟨a, b, c, d⟩
  unfold Ipv4Addr.parseStrict Ipv4Addr.format
  have ⟨ha1, ha2⟩ := natToDecString_u8_props a
  have ⟨hb1, hb2⟩ := natToDecString_u8_props b
  have ⟨hc1, hc2⟩ := natToDecString_u8_props c
  have ⟨hd1, hd2⟩ := natToDecString_u8_props d
  rw [splitOnChar_join4 ha1 hb1 hc1 hd1]
  simp [ha2, hb2, hc2, hd2]

/-- Converting an {name}`Ipv6Addr` to its 8-element segment array and back is an exact round-trip. -/
theorem Ipv6Addr.ofArray?_toArray (ip : Ipv6Addr) :
    Ipv6Addr.ofArray? ip.toArray = some ip := by
  cases ip
  rfl

/-- Converting an 8-element array to an {name}`Ipv6Addr` and back recovers the original array. -/
theorem Ipv6Addr.toArray_ofArray? {arr : Array UInt16} {ip : Ipv6Addr}
    (h : Ipv6Addr.ofArray? arr = some ip) :
    ip.toArray = arr := by
  unfold Ipv6Addr.ofArray? at h
  split at h
  · rename_i hsize
    simp only [Option.some.injEq] at h
    subst h
    apply Array.ext
    · simp [Ipv6Addr.toArray, hsize]
    · intro i hi1 hi2
      match i, hi1 with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
      | 6, _ => rfl
      | 7, _ => rfl
      | i + 8, hi1 => simp [Ipv6Addr.toArray] at hi1; omega
  · simp at h

/-!
## Hexadecimal, Percent-Encoding & UTF-8 Invariants
-/

/-- Decoding an uppercase hexadecimal nibble produced by {name}`hexCharUpper` recovers the nibble. -/
theorem hexDigitVal_hexCharUpper {n : Nat} (hn : n < 16) :
    hexDigitVal (hexCharUpper n) = some (UInt8.ofNat n) := by
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | n + 16, hn => omega

/-- Decoding a lowercase hexadecimal nibble produced by {name}`hexCharLower` recovers the nibble. -/
theorem hexDigitVal_hexCharLower {n : Nat} (hn : n < 16) :
    hexDigitVal (hexCharLower n) = some (UInt8.ofNat n) := by
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | n + 16, hn => omega

/-- WHATWG §1.3 encode-set inclusion: {name}`EncodeSet.c0Control` ⊆ {name}`EncodeSet.fragment`. -/
theorem shouldPercentEncode_c0Control_imp_fragment (b : UInt8)
    (h : shouldPercentEncode .c0Control b = true) :
    shouldPercentEncode .fragment b = true := by
  simp only [shouldPercentEncode] at h ⊢
  simp [h]

/-- WHATWG §1.3 encode-set inclusion: {name}`EncodeSet.c0Control` ⊆ {name}`EncodeSet.query`. -/
theorem shouldPercentEncode_c0Control_imp_query (b : UInt8)
    (h : shouldPercentEncode .c0Control b = true) :
    shouldPercentEncode .query b = true := by
  simp only [shouldPercentEncode] at h ⊢
  simp [h]

/-- WHATWG §1.3 encode-set inclusion: {name}`EncodeSet.query` ⊆ {name}`EncodeSet.specialQuery`. -/
theorem shouldPercentEncode_query_imp_specialQuery (b : UInt8)
    (h : shouldPercentEncode .query b = true) :
    shouldPercentEncode .specialQuery b = true := by
  simp only [shouldPercentEncode, Bool.or_eq_true] at h ⊢
  repeat first | (rcases h with h | h) | simp [h]

/-- WHATWG §1.3 encode-set inclusion: {name}`EncodeSet.query` ⊆ {name}`EncodeSet.path`. -/
theorem shouldPercentEncode_query_imp_path (b : UInt8)
    (h : shouldPercentEncode .query b = true) :
    shouldPercentEncode .path b = true := by
  simp only [shouldPercentEncode, Bool.or_eq_true] at h ⊢
  repeat first | (rcases h with h | h) | simp [h]

/-- WHATWG §1.3 encode-set inclusion: {name}`EncodeSet.path` ⊆ {name}`EncodeSet.userinfo`. -/
theorem shouldPercentEncode_path_imp_userinfo (b : UInt8)
    (h : shouldPercentEncode .path b = true) :
    shouldPercentEncode .userinfo b = true := by
  simp only [shouldPercentEncode, Bool.or_eq_true] at h ⊢
  repeat first | (rcases h with h | h) | simp [h]

/-- WHATWG §1.3 encode-set inclusion: {name}`EncodeSet.userinfo` ⊆ {name}`EncodeSet.component`. -/
theorem shouldPercentEncode_userinfo_imp_component (b : UInt8)
    (h : shouldPercentEncode .userinfo b = true) :
    shouldPercentEncode .component b = true := by
  simp only [shouldPercentEncode, Bool.or_eq_true] at h ⊢
  repeat first | (rcases h with h | h) | simp [h]

/-- Percent-decoding a single byte formatted by {name}`percentEncodeByte` recovers that exact byte. -/
theorem percentDecodeBytes_percentEncodeByte (b : UInt8) :
    percentDecodeBytes (percentEncodeByte b) = ByteArray.mk #[b] := by
  unfold percentDecodeBytes percentEncodeByte
  rw [String.toList_ofList]
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  have hhi : b.toNat / 16 < 16 := by omega
  have hlo : b.toNat % 16 < 16 := by omega
  simp only [percentDecodeBytes.go, hexDigitVal_hexCharUpper hhi, hexDigitVal_hexCharUpper hlo]
  have hbyte : UInt8.ofNat (b.toNat / 16) * 16 + UInt8.ofNat (b.toNat % 16) = b := by
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_add, UInt8.toNat_mul, UInt8.toNat_ofNat]
    change (((b.toNat / 16 % 256) * (16 % 256) % 256) + (b.toNat % 16 % 256)) % 256 = b.toNat
    omega
  rw [hbyte]
  rfl

private theorem uint8_ofNat_toNat_of_lt {k : Nat} (hk : k < 256) :
    (UInt8.ofNat k).toNat = k := by
  simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  omega

private theorem nat_or_low_add {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.mul_comm a (2 ^ k), Nat.testBit_two_pow_mul_add a hb,
      Nat.mul_comm (2 ^ k) a, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hj : j < k
  · have hge : ¬ (j ≥ k) := by omega
    simp [hj, hge]
  · have hge : j ≥ k := by omega
    have hblt : b.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
    simp [hj, hge, hblt]

private theorem char_ofNat_toNat_eq (c : Char) : Char.ofNat c.toNat = c := by
  cases c with
  | mk val valid =>
    apply Char.ext
    apply UInt32.toNat_inj.mp
    unfold Char.ofNat Char.toNat
    have hv : Nat.IsValidChar val.toNat := valid
    simp only [hv, ↓reduceDIte, Char.ofNatAux]
    rfl

private theorem utf8DecodeLossy_1 {b0 : UInt8} (h1 : b0 ≤ 0x7F) :
    utf8DecodeLossy (ByteArray.mk #[b0]) = String.singleton (Char.ofNat b0.toNat) := by
  unfold utf8DecodeLossy utf8DecodeLossy.go
  have hsz : (ByteArray.mk #[b0]).size = 1 := rfl
  have hg0 : (ByteArray.mk #[b0])[0] = b0 := rfl
  simp only [hsz, hg0, h1, ↓reduceIte]
  rfl

private theorem utf8DecodeLossy_2 {b0 b1 : UInt8}
    (h1 : ¬ (b0 ≤ 0x7F)) (h2 : 0xC2 ≤ b0) (h3 : b0 ≤ 0xDF)
    (h4 : 0x80 ≤ b1) (h5 : b1 ≤ 0xBF) :
    utf8DecodeLossy (ByteArray.mk #[b0, b1]) =
      String.singleton (Char.ofNat (((b0.toNat &&& 0x1F) <<< 6) ||| (b1.toNat &&& 0x3F))) := by
  unfold utf8DecodeLossy utf8DecodeLossy.go
  have hsz : (ByteArray.mk #[b0, b1]).size = 2 := rfl
  have hg0 : (ByteArray.mk #[b0, b1])[0] = b0 := rfl
  have hg1 : (ByteArray.mk #[b0, b1])[1] = b1 := rfl
  simp only [hsz, hg0, hg1, h1, h2, h3, h4, h5, decide_true, Bool.and_self, ↓reduceIte]
  rfl

private theorem utf8DecodeLossy_3 {b0 b1 b2 : UInt8}
    (h1 : ¬ (b0 ≤ 0x7F)) (h2 : ¬ (b0 ≤ 0xDF)) (h3 : 0xE0 ≤ b0) (h4 : b0 ≤ 0xEF)
    (h5 : (if b0 == 0xE0 then (0xA0 : UInt8) else 0x80) ≤ b1)
    (h6 : b1 ≤ (if b0 == 0xED then (0x9F : UInt8) else 0xBF))
    (h7 : 0x80 ≤ b2) (h8 : b2 ≤ 0xBF) :
    utf8DecodeLossy (ByteArray.mk #[b0, b1, b2]) =
      String.singleton (Char.ofNat
        (((b0.toNat &&& 0x0F) <<< 12) ||| ((b1.toNat &&& 0x3F) <<< 6) ||| (b2.toNat &&& 0x3F))) := by
  unfold utf8DecodeLossy utf8DecodeLossy.go
  have hsz : (ByteArray.mk #[b0, b1, b2]).size = 3 := rfl
  have hg0 : (ByteArray.mk #[b0, b1, b2])[0] = b0 := rfl
  have hg1 : (ByteArray.mk #[b0, b1, b2])[1] = b1 := rfl
  have hg2 : (ByteArray.mk #[b0, b1, b2])[2] = b2 := rfl
  have h2f : decide (b0 ≤ 0xDF) = false := decide_eq_false h2
  simp only [hsz, hg0, hg1, hg2, h1, h2f, h3, h4, h5, h6, h7, h8,
    decide_true, Bool.and_self, Bool.and_false, ↓reduceIte]
  unfold utf8DecodeLossy.go
  simp only [hsz]
  rfl

private theorem utf8DecodeLossy_4 {b0 b1 b2 b3 : UInt8}
    (h1 : ¬ (b0 ≤ 0x7F)) (h2 : ¬ (b0 ≤ 0xDF)) (h3 : ¬ (b0 ≤ 0xEF))
    (h4 : 0xF0 ≤ b0) (h5 : b0 ≤ 0xF4)
    (h6 : (if b0 == 0xF0 then (0x90 : UInt8) else 0x80) ≤ b1)
    (h7 : b1 ≤ (if b0 == 0xF4 then (0x8F : UInt8) else 0xBF))
    (h8 : 0x80 ≤ b2) (h9 : b2 ≤ 0xBF)
    (h10 : 0x80 ≤ b3) (h11 : b3 ≤ 0xBF) :
    utf8DecodeLossy (ByteArray.mk #[b0, b1, b2, b3]) =
      String.singleton (Char.ofNat
        (((b0.toNat &&& 0x07) <<< 18) ||| ((b1.toNat &&& 0x3F) <<< 12) |||
         ((b2.toNat &&& 0x3F) <<< 6) ||| (b3.toNat &&& 0x3F))) := by
  unfold utf8DecodeLossy utf8DecodeLossy.go
  have hsz : (ByteArray.mk #[b0, b1, b2, b3]).size = 4 := rfl
  have hg0 : (ByteArray.mk #[b0, b1, b2, b3])[0] = b0 := rfl
  have hg1 : (ByteArray.mk #[b0, b1, b2, b3])[1] = b1 := rfl
  have hg2 : (ByteArray.mk #[b0, b1, b2, b3])[2] = b2 := rfl
  have hg3 : (ByteArray.mk #[b0, b1, b2, b3])[3] = b3 := rfl
  have h2f : decide (b0 ≤ 0xDF) = false := decide_eq_false h2
  have h3f : decide (b0 ≤ 0xEF) = false := decide_eq_false h3
  simp only [hsz, hg0, hg1, hg2, hg3, h1, h2f, h3f, h4, h5, h6, h7, h8, h9, h10, h11,
    decide_true, Bool.and_self, Bool.and_false, ↓reduceIte]
  unfold utf8DecodeLossy.go
  simp only [hsz]
  rfl

/-- Lossy UTF-8 decoding of the UTF-8 encoding of any Unicode scalar value recovers the exact character. -/
theorem utf8DecodeLossy_utf8EncodeChar (c : Char) :
    utf8DecodeLossy (ByteArray.mk (utf8EncodeChar c).toArray) = String.singleton c := by
  have hvalid : Nat.IsValidChar c.toNat := c.isValidChar_val
  have hchar := char_ofNat_toNat_eq c
  unfold utf8EncodeChar
  by_cases h1 : c.toNat < 0x80
  · simp only [h1, ↓reduceIte]
    have hmod : (UInt8.ofNat c.toNat).toNat = c.toNat := uint8_ofNat_toNat_of_lt (by omega)
    have hle : UInt8.ofNat c.toNat ≤ 0x7F := by
      rw [UInt8.le_iff_toNat_le, hmod]
      change c.toNat ≤ 127
      omega
    have hstep := utf8DecodeLossy_1 hle
    rw [hmod, hchar] at hstep
    exact hstep
  · by_cases h2 : c.toNat < 0x800
    · simp only [h1, h2, ↓reduceIte]
      have hb0_val : (0xC0 ||| (c.toNat >>> 6)) = 192 + c.toNat / 64 := by
        rw [Nat.shiftRight_eq_div_pow]
        have := nat_or_low_add (a := 3) (b := c.toNat / 2 ^ 6) (k := 6) (by omega)
        simpa using this
      have hb1_val : (0x80 ||| (c.toNat &&& 0x3F)) = 128 + c.toNat % 64 := by
        have hand : c.toNat &&& 0x3F = c.toNat % 64 := by
          simpa using Nat.and_two_pow_sub_one_eq_mod c.toNat 6
        rw [hand]
        have := nat_or_low_add (a := 2) (b := c.toNat % 64) (k := 6) (by omega)
        simpa using this
      let b0 := UInt8.ofNat (0xC0 ||| (c.toNat >>> 6))
      let b1 := UInt8.ofNat (0x80 ||| (c.toNat &&& 0x3F))
      have hb0_nat : b0.toNat = 192 + c.toNat / 64 := by
        show (UInt8.ofNat (0xC0 ||| (c.toNat >>> 6))).toNat = _
        rw [hb0_val]; exact uint8_ofNat_toNat_of_lt (by omega)
      have hb1_nat : b1.toNat = 128 + c.toNat % 64 := by
        show (UInt8.ofNat (0x80 ||| (c.toNat &&& 0x3F))).toNat = _
        rw [hb1_val]; exact uint8_ofNat_toNat_of_lt (by omega)
      have hnot7f : ¬ (b0 ≤ 0x7F) := by
        rw [UInt8.le_iff_toNat_le, hb0_nat]; change ¬ (192 + c.toNat / 64 ≤ 127); omega
      have hc2 : (0xC2 : UInt8) ≤ b0 := by
        rw [UInt8.le_iff_toNat_le, hb0_nat]; change 194 ≤ 192 + c.toNat / 64; omega
      have hdf : b0 ≤ (0xDF : UInt8) := by
        rw [UInt8.le_iff_toNat_le, hb0_nat]; change 192 + c.toNat / 64 ≤ 223; omega
      have h80 : (0x80 : UInt8) ≤ b1 := by
        rw [UInt8.le_iff_toNat_le, hb1_nat]; change 128 ≤ 128 + c.toNat % 64; omega
      have hbf : b1 ≤ (0xBF : UInt8) := by
        rw [UInt8.le_iff_toNat_le, hb1_nat]; change 128 + c.toNat % 64 ≤ 191; omega
      have hcp : ((b0.toNat &&& 0x1F) <<< 6) ||| (b1.toNat &&& 0x3F) = c.toNat := by
        rw [hb0_nat, hb1_nat]
        have hpart0 : (192 + c.toNat / 64) &&& 0x1F = c.toNat / 64 := by
          have := Nat.and_two_pow_sub_one_eq_mod (192 + c.toNat / 64) 5
          simpa [show (192 + c.toNat / 64) % 32 = c.toNat / 64 by omega] using this
        have hpart1 : (128 + c.toNat % 64) &&& 0x3F = c.toNat % 64 := by
          have := Nat.and_two_pow_sub_one_eq_mod (128 + c.toNat % 64) 6
          simpa [show (128 + c.toNat % 64) % 64 = c.toNat % 64 by omega] using this
        rw [hpart0, hpart1, Nat.shiftLeft_eq]
        have := nat_or_low_add (a := c.toNat / 64) (b := c.toNat % 64) (k := 6) (by omega)
        rw [this]; omega
      have hstep := utf8DecodeLossy_2 hnot7f hc2 hdf h80 hbf
      rw [hcp, hchar] at hstep
      exact hstep
    · by_cases h3 : c.toNat < 0x10000
      · simp only [h1, h2, h3, ↓reduceIte]
        have hnosur : c.toNat < 0xD800 ∨ 0xE000 ≤ c.toNat := by
          rcases hvalid with hl | ⟨hr1, _⟩
          · exact Or.inl hl
          · exact Or.inr hr1
        have hb0_val : (0xE0 ||| (c.toNat >>> 12)) = 224 + c.toNat / 4096 := by
          rw [Nat.shiftRight_eq_div_pow]
          have := nat_or_low_add (a := 14) (b := c.toNat / 2 ^ 12) (k := 4) (by omega)
          simpa using this
        have hb1_val : (0x80 ||| ((c.toNat >>> 6) &&& 0x3F)) = 128 + (c.toNat / 64) % 64 := by
          rw [Nat.shiftRight_eq_div_pow]
          have hand : (c.toNat / 2 ^ 6) &&& 0x3F = (c.toNat / 64) % 64 := by
            simpa using Nat.and_two_pow_sub_one_eq_mod (c.toNat / 64) 6
          rw [hand]
          have := nat_or_low_add (a := 2) (b := (c.toNat / 64) % 64) (k := 6) (by omega)
          simpa using this
        have hb2_val : (0x80 ||| (c.toNat &&& 0x3F)) = 128 + c.toNat % 64 := by
          have hand : c.toNat &&& 0x3F = c.toNat % 64 := by
            simpa using Nat.and_two_pow_sub_one_eq_mod c.toNat 6
          rw [hand]
          have := nat_or_low_add (a := 2) (b := c.toNat % 64) (k := 6) (by omega)
          simpa using this
        let b0 := UInt8.ofNat (0xE0 ||| (c.toNat >>> 12))
        let b1 := UInt8.ofNat (0x80 ||| ((c.toNat >>> 6) &&& 0x3F))
        let b2 := UInt8.ofNat (0x80 ||| (c.toNat &&& 0x3F))
        have hb0_nat : b0.toNat = 224 + c.toNat / 4096 := by
          show (UInt8.ofNat (0xE0 ||| (c.toNat >>> 12))).toNat = _
          rw [hb0_val]; exact uint8_ofNat_toNat_of_lt (by omega)
        have hb1_nat : b1.toNat = 128 + (c.toNat / 64) % 64 := by
          show (UInt8.ofNat (0x80 ||| ((c.toNat >>> 6) &&& 0x3F))).toNat = _
          rw [hb1_val]; exact uint8_ofNat_toNat_of_lt (by omega)
        have hb2_nat : b2.toNat = 128 + c.toNat % 64 := by
          show (UInt8.ofNat (0x80 ||| (c.toNat &&& 0x3F))).toNat = _
          rw [hb2_val]; exact uint8_ofNat_toNat_of_lt (by omega)
        have hnot7f : ¬ (b0 ≤ 0x7F) := by
          rw [UInt8.le_iff_toNat_le, hb0_nat]; change ¬ (224 + c.toNat / 4096 ≤ 127); omega
        have hnotdf : ¬ (b0 ≤ 0xDF) := by
          rw [UInt8.le_iff_toNat_le, hb0_nat]; change ¬ (224 + c.toNat / 4096 ≤ 223); omega
        have he0 : (0xE0 : UInt8) ≤ b0 := by
          rw [UInt8.le_iff_toNat_le, hb0_nat]; change 224 ≤ 224 + c.toNat / 4096; omega
        have hef : b0 ≤ (0xEF : UInt8) := by
          rw [UInt8.le_iff_toNat_le, hb0_nat]; change 224 + c.toNat / 4096 ≤ 239; omega
        have hb1_lo : (if b0 == 0xE0 then (0xA0 : UInt8) else 0x80) ≤ b1 := by
          split
          · rename_i heq
            have h0 : 224 + c.toNat / 4096 = 224 := by
              have := congrArg UInt8.toNat (beq_iff_eq.mp heq)
              rw [hb0_nat] at this; exact this
            rw [UInt8.le_iff_toNat_le, hb1_nat]; change 160 ≤ 128 + (c.toNat / 64) % 64; omega
          · rw [UInt8.le_iff_toNat_le, hb1_nat]; change 128 ≤ 128 + (c.toNat / 64) % 64; omega
        have hb1_hi : b1 ≤ (if b0 == 0xED then (0x9F : UInt8) else 0xBF) := by
          split
          · rename_i heq
            have h0 : 224 + c.toNat / 4096 = 237 := by
              have := congrArg UInt8.toNat (beq_iff_eq.mp heq)
              rw [hb0_nat] at this; exact this
            rw [UInt8.le_iff_toNat_le, hb1_nat]; change 128 + (c.toNat / 64) % 64 ≤ 159; omega
          · rw [UInt8.le_iff_toNat_le, hb1_nat]; change 128 + (c.toNat / 64) % 64 ≤ 191; omega
        have h2_80 : (0x80 : UInt8) ≤ b2 := by
          rw [UInt8.le_iff_toNat_le, hb2_nat]; change 128 ≤ 128 + c.toNat % 64; omega
        have h2_bf : b2 ≤ (0xBF : UInt8) := by
          rw [UInt8.le_iff_toNat_le, hb2_nat]; change 128 + c.toNat % 64 ≤ 191; omega
        have hcp :
            ((b0.toNat &&& 0x0F) <<< 12) ||| ((b1.toNat &&& 0x3F) <<< 6) ||| (b2.toNat &&& 0x3F) = c.toNat := by
          rw [hb0_nat, hb1_nat, hb2_nat]
          have hp0 : (224 + c.toNat / 4096) &&& 0x0F = c.toNat / 4096 := by
            have := Nat.and_two_pow_sub_one_eq_mod (224 + c.toNat / 4096) 4
            simpa [show (224 + c.toNat / 4096) % 16 = c.toNat / 4096 by omega] using this
          have hp1 : (128 + (c.toNat / 64) % 64) &&& 0x3F = (c.toNat / 64) % 64 := by
            have := Nat.and_two_pow_sub_one_eq_mod (128 + (c.toNat / 64) % 64) 6
            simpa [show (128 + (c.toNat / 64) % 64) % 64 = (c.toNat / 64) % 64 by omega] using this
          have hp2 : (128 + c.toNat % 64) &&& 0x3F = c.toNat % 64 := by
            have := Nat.and_two_pow_sub_one_eq_mod (128 + c.toNat % 64) 6
            simpa [show (128 + c.toNat % 64) % 64 = c.toNat % 64 by omega] using this
          rw [hp0, hp1, hp2, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
          have hor1 : (c.toNat / 4096 * 2 ^ 12) ||| ((c.toNat / 64) % 64 * 2 ^ 6) =
              (c.toNat / 64) * 2 ^ 6 := by
            have := nat_or_low_add (a := c.toNat / 4096) (b := (c.toNat / 64) % 64 * 2 ^ 6) (k := 12) (by omega)
            rw [this]; omega
          rw [hor1]
          have := nat_or_low_add (a := c.toNat / 64) (b := c.toNat % 64) (k := 6) (by omega)
          rw [this]; omega
        have hstep := utf8DecodeLossy_3 hnot7f hnotdf he0 hef hb1_lo hb1_hi h2_80 h2_bf
        rw [hcp, hchar] at hstep
        exact hstep
      · simp only [h1, h2, h3, ↓reduceIte]
        have hlt110000 : c.toNat < 0x110000 := by
          rcases hvalid with hl | ⟨_, hr2⟩
          · omega
          · exact hr2
        have hb0_val : (0xF0 ||| (c.toNat >>> 18)) = 240 + c.toNat / 262144 := by
          rw [Nat.shiftRight_eq_div_pow]
          have := nat_or_low_add (a := 30) (b := c.toNat / 2 ^ 18) (k := 3) (by omega)
          simpa using this
        have hb1_val : (0x80 ||| ((c.toNat >>> 12) &&& 0x3F)) = 128 + (c.toNat / 4096) % 64 := by
          rw [Nat.shiftRight_eq_div_pow]
          have hand : (c.toNat / 2 ^ 12) &&& 0x3F = (c.toNat / 4096) % 64 := by
            simpa using Nat.and_two_pow_sub_one_eq_mod (c.toNat / 4096) 6
          rw [hand]
          have := nat_or_low_add (a := 2) (b := (c.toNat / 4096) % 64) (k := 6) (by omega)
          simpa using this
        have hb2_val : (0x80 ||| ((c.toNat >>> 6) &&& 0x3F)) = 128 + (c.toNat / 64) % 64 := by
          rw [Nat.shiftRight_eq_div_pow]
          have hand : (c.toNat / 2 ^ 6) &&& 0x3F = (c.toNat / 64) % 64 := by
            simpa using Nat.and_two_pow_sub_one_eq_mod (c.toNat / 64) 6
          rw [hand]
          have := nat_or_low_add (a := 2) (b := (c.toNat / 64) % 64) (k := 6) (by omega)
          simpa using this
        have hb3_val : (0x80 ||| (c.toNat &&& 0x3F)) = 128 + c.toNat % 64 := by
          have hand : c.toNat &&& 0x3F = c.toNat % 64 := by
            simpa using Nat.and_two_pow_sub_one_eq_mod c.toNat 6
          rw [hand]
          have := nat_or_low_add (a := 2) (b := c.toNat % 64) (k := 6) (by omega)
          simpa using this
        let b0 := UInt8.ofNat (0xF0 ||| (c.toNat >>> 18))
        let b1 := UInt8.ofNat (0x80 ||| ((c.toNat >>> 12) &&& 0x3F))
        let b2 := UInt8.ofNat (0x80 ||| ((c.toNat >>> 6) &&& 0x3F))
        let b3 := UInt8.ofNat (0x80 ||| (c.toNat &&& 0x3F))
        have hb0_nat : b0.toNat = 240 + c.toNat / 262144 := by
          show (UInt8.ofNat (0xF0 ||| (c.toNat >>> 18))).toNat = _
          rw [hb0_val]; exact uint8_ofNat_toNat_of_lt (by omega)
        have hb1_nat : b1.toNat = 128 + (c.toNat / 4096) % 64 := by
          show (UInt8.ofNat (0x80 ||| ((c.toNat >>> 12) &&& 0x3F))).toNat = _
          rw [hb1_val]; exact uint8_ofNat_toNat_of_lt (by omega)
        have hb2_nat : b2.toNat = 128 + (c.toNat / 64) % 64 := by
          show (UInt8.ofNat (0x80 ||| ((c.toNat >>> 6) &&& 0x3F))).toNat = _
          rw [hb2_val]; exact uint8_ofNat_toNat_of_lt (by omega)
        have hb3_nat : b3.toNat = 128 + c.toNat % 64 := by
          show (UInt8.ofNat (0x80 ||| (c.toNat &&& 0x3F))).toNat = _
          rw [hb3_val]; exact uint8_ofNat_toNat_of_lt (by omega)
        have hnot7f : ¬ (b0 ≤ 0x7F) := by
          rw [UInt8.le_iff_toNat_le, hb0_nat]; change ¬ (240 + c.toNat / 262144 ≤ 127); omega
        have hnotdf : ¬ (b0 ≤ 0xDF) := by
          rw [UInt8.le_iff_toNat_le, hb0_nat]; change ¬ (240 + c.toNat / 262144 ≤ 223); omega
        have hnotef : ¬ (b0 ≤ 0xEF) := by
          rw [UInt8.le_iff_toNat_le, hb0_nat]; change ¬ (240 + c.toNat / 262144 ≤ 239); omega
        have hf0 : (0xF0 : UInt8) ≤ b0 := by
          rw [UInt8.le_iff_toNat_le, hb0_nat]; change 240 ≤ 240 + c.toNat / 262144; omega
        have hf4 : b0 ≤ (0xF4 : UInt8) := by
          rw [UInt8.le_iff_toNat_le, hb0_nat]; change 240 + c.toNat / 262144 ≤ 244; omega
        have hb1_lo : (if b0 == 0xF0 then (0x90 : UInt8) else 0x80) ≤ b1 := by
          split
          · rename_i heq
            have h0 : 240 + c.toNat / 262144 = 240 := by
              have := congrArg UInt8.toNat (beq_iff_eq.mp heq)
              rw [hb0_nat] at this; exact this
            rw [UInt8.le_iff_toNat_le, hb1_nat]; change 144 ≤ 128 + (c.toNat / 4096) % 64; omega
          · rw [UInt8.le_iff_toNat_le, hb1_nat]; change 128 ≤ 128 + (c.toNat / 4096) % 64; omega
        have hb1_hi : b1 ≤ (if b0 == 0xF4 then (0x8F : UInt8) else 0xBF) := by
          split
          · rename_i heq
            have h0 : 240 + c.toNat / 262144 = 244 := by
              have := congrArg UInt8.toNat (beq_iff_eq.mp heq)
              rw [hb0_nat] at this; exact this
            rw [UInt8.le_iff_toNat_le, hb1_nat]; change 128 + (c.toNat / 4096) % 64 ≤ 143; omega
          · rw [UInt8.le_iff_toNat_le, hb1_nat]; change 128 + (c.toNat / 4096) % 64 ≤ 191; omega
        have h2_80 : (0x80 : UInt8) ≤ b2 := by
          rw [UInt8.le_iff_toNat_le, hb2_nat]; change 128 ≤ 128 + (c.toNat / 64) % 64; omega
        have h2_bf : b2 ≤ (0xBF : UInt8) := by
          rw [UInt8.le_iff_toNat_le, hb2_nat]; change 128 + (c.toNat / 64) % 64 ≤ 191; omega
        have h3_80 : (0x80 : UInt8) ≤ b3 := by
          rw [UInt8.le_iff_toNat_le, hb3_nat]; change 128 ≤ 128 + c.toNat % 64; omega
        have h3_bf : b3 ≤ (0xBF : UInt8) := by
          rw [UInt8.le_iff_toNat_le, hb3_nat]; change 128 + c.toNat % 64 ≤ 191; omega
        have hcp :
            ((b0.toNat &&& 0x07) <<< 18) ||| ((b1.toNat &&& 0x3F) <<< 12) |||
            ((b2.toNat &&& 0x3F) <<< 6) ||| (b3.toNat &&& 0x3F) = c.toNat := by
          rw [hb0_nat, hb1_nat, hb2_nat, hb3_nat]
          have hp0 : (240 + c.toNat / 262144) &&& 0x07 = c.toNat / 262144 := by
            have := Nat.and_two_pow_sub_one_eq_mod (240 + c.toNat / 262144) 3
            simpa [show (240 + c.toNat / 262144) % 8 = c.toNat / 262144 by omega] using this
          have hp1 : (128 + (c.toNat / 4096) % 64) &&& 0x3F = (c.toNat / 4096) % 64 := by
            have := Nat.and_two_pow_sub_one_eq_mod (128 + (c.toNat / 4096) % 64) 6
            simpa [show (128 + (c.toNat / 4096) % 64) % 64 = (c.toNat / 4096) % 64 by omega] using this
          have hp2 : (128 + (c.toNat / 64) % 64) &&& 0x3F = (c.toNat / 64) % 64 := by
            have := Nat.and_two_pow_sub_one_eq_mod (128 + (c.toNat / 64) % 64) 6
            simpa [show (128 + (c.toNat / 64) % 64) % 64 = (c.toNat / 64) % 64 by omega] using this
          have hp3 : (128 + c.toNat % 64) &&& 0x3F = c.toNat % 64 := by
            have := Nat.and_two_pow_sub_one_eq_mod (128 + c.toNat % 64) 6
            simpa [show (128 + c.toNat % 64) % 64 = c.toNat % 64 by omega] using this
          rw [hp0, hp1, hp2, hp3, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
          have hor1 : (c.toNat / 262144 * 2 ^ 18) ||| ((c.toNat / 4096) % 64 * 2 ^ 12) =
              (c.toNat / 4096) * 2 ^ 12 := by
            have := nat_or_low_add (a := c.toNat / 262144) (b := (c.toNat / 4096) % 64 * 2 ^ 12) (k := 18) (by omega)
            rw [this]; omega
          rw [hor1]
          have hor2 : (c.toNat / 4096 * 2 ^ 12) ||| ((c.toNat / 64) % 64 * 2 ^ 6) =
              (c.toNat / 64) * 2 ^ 6 := by
            have := nat_or_low_add (a := c.toNat / 4096) (b := (c.toNat / 64) % 64 * 2 ^ 6) (k := 12) (by omega)
            rw [this]; omega
          rw [hor2]
          have := nat_or_low_add (a := c.toNat / 64) (b := c.toNat % 64) (k := 6) (by omega)
          rw [this]; omega
        have hstep := utf8DecodeLossy_4 hnot7f hnotdf hnotef hf0 hf4 hb1_lo hb1_hi h2_80 h2_bf h3_80 h3_bf
        rw [hcp, hchar] at hstep
        exact hstep

/-- {name}`toAsciiLowerChar` is idempotent on all Unicode scalar values. -/
theorem toAsciiLowerChar_idempotent (c : Char) :
    toAsciiLowerChar (toAsciiLowerChar c) = toAsciiLowerChar c := by
  unfold toAsciiLowerChar
  by_cases h : ('A' ≤ c && c ≤ 'Z') = true
  · simp only [h, ↓reduceIte]
    have h1 : 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h
      exact h
    have hv : (Char.ofNat (c.toNat + 32)).val.toNat = c.val.toNat + 32 := by
      have hvalid : Nat.IsValidChar (c.val.toNat + 32) := Or.inl (by omega)
      simp only [Char.ofNat, Char.toNat, hvalid, ↓reduceDIte, Char.ofNatAux]
      rfl
    have hnot : ('A' ≤ Char.ofNat (c.toNat + 32) && Char.ofNat (c.toNat + 32) ≤ 'Z') = false := by
      rw [Bool.and_eq_false_iff]
      right
      simp only [decide_eq_false_iff_not, Char.le_def, UInt32.le_iff_toNat_le, hv]
      change ¬ (c.val.toNat + 32 ≤ 90)
      omega
    simp [hnot]
  · simp [h]

/-- {name}`toAsciiLower` is idempotent on all strings. -/
theorem toAsciiLower_idempotent (s : String) :
    toAsciiLower (toAsciiLower s) = toAsciiLower s := by
  unfold toAsciiLower
  rw [String.toList_ofList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact toAsciiLowerChar_idempotent c

/-!
## RFC 3492 Punycode Invariants
-/

/-- Decoding a base-36 Punycode digit encoded by {name}`Punycode.encodeDigit` recovers the digit. -/
theorem Punycode.decodeDigit_encodeDigit {d : Nat} (hd : d < 36) :
    Punycode.decodeDigit (Punycode.encodeDigit d) = some d := by
  match d, hd with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
  | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
  | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl | 19, _ => rfl
  | 20, _ => rfl | 21, _ => rfl | 22, _ => rfl | 23, _ => rfl
  | 24, _ => rfl | 25, _ => rfl | 26, _ => rfl | 27, _ => rfl
  | 28, _ => rfl | 29, _ => rfl | 30, _ => rfl | 31, _ => rfl
  | 32, _ => rfl | 33, _ => rfl | 34, _ => rfl | 35, _ => rfl
  | d + 36, hd => omega

/-- The RFC 3492 §5 threshold function always lies within {lit}`[tmin, tmax]` ({lit}`[1, 26]`). -/
theorem Punycode.threshold_bounds (k bias : Nat) :
    Punycode.tmin ≤ Punycode.threshold k bias ∧ Punycode.threshold k bias ≤ Punycode.tmax := by
  unfold Punycode.threshold Punycode.tmin Punycode.tmax
  split
  · omega
  · split <;> omega

/-- Pure ASCII domain labels are returned unchanged by {name}`Punycode.encodeLabel`. -/
theorem Punycode.encodeLabel_of_isAscii {s : String} (h : Punycode.isAscii s = true) :
    Punycode.encodeLabel s = .ok s := by
  simp [Punycode.encodeLabel, h]

/-- Labels without the {lit}`xn--` ACE prefix are returned unchanged by {name}`Punycode.decodeLabel`. -/
theorem Punycode.decodeLabel_of_not_hasAcePrefix {s : String} (h : Punycode.hasAcePrefix s = false) :
    Punycode.decodeLabel s = .ok s := by
  simp [Punycode.decodeLabel, h]

/-!
## Origins, Special Schemes & Query Pair Invariants
-/

/-- The opaque security origin always serializes to {lit}`"null"`. -/
theorem Origin.asciiSerialization_opaque :
    Origin.opaque.asciiSerialization = "null" := rfl

/-- The opaque security origin is not a tuple origin. -/
theorem Origin.isTuple_opaque : Origin.opaque.isTuple = false := rfl

/-- Every tuple security origin reports {name}`Origin.isTuple` as {lit}`true`. -/
theorem Origin.isTuple_tuple (scheme : String) (host : Host) (port : UInt16) :
    (Origin.tuple scheme host port).isTuple = true := rfl

/-- Every scheme that has a default port is a WHATWG special scheme. -/
theorem defaultPortForScheme_isSpecial {scheme : String} {port : UInt16}
    (h : defaultPortForScheme scheme = some port) :
    isSpecialScheme scheme = true := by
  unfold defaultPortForScheme at h
  split at h <;> simp_all [isSpecialScheme]

/-- Removing all entries for {lit}`key` causes {name}`Query.get?` to return {lit}`none`. -/
theorem Query.get?_removeKey_self (pairs : List (String × String)) (key : String) :
    Query.get? (Query.removeKey pairs key) key = none := by
  unfold Query.get? Query.removeKey
  have hfind : (pairs.filter (fun p => p.1 != key)).find? (fun p => p.1 == key) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have hmem := List.mem_filter.mp hp
    simp only [bne_iff_ne, ne_eq] at hmem
    simp [hmem.2]
  rw [hfind]

/-- Removing all entries for {lit}`key` causes {name}`Query.getAll` to return the empty list. -/
theorem Query.getAll_removeKey_self (pairs : List (String × String)) (key : String) :
    Query.getAll (Query.removeKey pairs key) key = [] := by
  unfold Query.getAll Query.removeKey
  simp [List.filterMap_filter]

/-- Removing entries for {lit}`k1` does not affect {name}`Query.get?` for any distinct key {lit}`k2`. -/
theorem Query.get?_removeKey_ne (pairs : List (String × String)) {k1 k2 : String}
    (hne : k1 ≠ k2) :
    Query.get? (Query.removeKey pairs k1) k2 = Query.get? pairs k2 := by
  unfold Query.get? Query.removeKey
  have hfind : (pairs.filter (fun p => p.1 != k1)).find? (fun p => p.1 == k2) =
      pairs.find? (fun p => p.1 == k2) := by
    induction pairs with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, v⟩
      by_cases hk1 : k = k1
      · subst hk1
        have hne2 : (k == k2) = false := beq_false_of_ne hne
        simp [hne2, ih]
      · have hne1 : (k != k1) = true := by simp [hk1]
        by_cases hk2 : k = k2
        · subst hk2
          simp [hne1]
        · have hne2 : (k == k2) = false := beq_false_of_ne hk2
          simp [hne1, hne2, ih]
  rw [hfind]

/-- {name}`Query.removeKey` is idempotent. -/
theorem Query.removeKey_idempotent (pairs : List (String × String)) (key : String) :
    Query.removeKey (Query.removeKey pairs key) key = Query.removeKey pairs key := by
  unfold Query.removeKey
  simp [List.filter_filter]

private theorem Query.setPair_go_getAll_true (key value : String) (acc rest : List (String × String))
    (hacc : Query.getAll acc.reverse key = [value]) :
    Query.getAll (Query.setPair.go key value true acc rest) key = [value] := by
  induction rest generalizing acc with
  | nil => exact hacc
  | cons p tl ih =>
    rcases p with ⟨k, v⟩
    unfold Query.setPair.go
    by_cases hk : k = key
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ih acc hacc
    · have hne : (k == key) = false := beq_false_of_ne hk
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      apply ih ((k, v) :: acc)
      unfold Query.getAll at hacc ⊢
      rw [List.reverse_cons, List.filterMap_append, hacc]
      simp [hk]

private theorem Query.setPair_go_getAll_false (key value : String) (acc rest : List (String × String))
    (hacc : Query.getAll acc.reverse key = []) :
    Query.getAll (Query.setPair.go key value false acc rest) key = [value] := by
  induction rest generalizing acc with
  | nil =>
    unfold Query.setPair.go
    unfold Query.getAll at hacc ⊢
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.reverse_cons, List.filterMap_append, hacc]
    simp
  | cons p tl ih =>
    rcases p with ⟨k, v⟩
    unfold Query.setPair.go
    by_cases hk : k = key
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte]
      apply Query.setPair_go_getAll_true k value ((k, value) :: acc) tl
      unfold Query.getAll at hacc ⊢
      rw [List.reverse_cons, List.filterMap_append, hacc]
      simp
    · have hne : (k == key) = false := beq_false_of_ne hk
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      apply ih ((k, v) :: acc)
      unfold Query.getAll at hacc ⊢
      rw [List.reverse_cons, List.filterMap_append, hacc]
      simp [hk]

/-- After {name}`Query.setPair`, {name}`Query.getAll` for that key returns the singleton {lit}`[value]`. -/
theorem Query.getAll_setPair_self (pairs : List (String × String)) (key value : String) :
    Query.getAll (Query.setPair pairs key value) key = [value] :=
  Query.setPair_go_getAll_false key value [] pairs rfl

private theorem Query.get?_eq_head?_getAll (pairs : List (String × String)) (key : String) :
    Query.get? pairs key = (Query.getAll pairs key).head? := by
  unfold Query.get? Query.getAll
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    by_cases hk : k = key
    · subst hk; simp
    · simp [hk, ih]

/-- After {name}`Query.setPair`, {name}`Query.get?` for that key returns {lit}`some value`. -/
theorem Query.get?_setPair_self (pairs : List (String × String)) (key value : String) :
    Query.get? (Query.setPair pairs key value) key = some value := by
  rw [Query.get?_eq_head?_getAll, Query.getAll_setPair_self]
  rfl

/-!
## WHATWG {name}`Url` Structural & Mutation Laws
-/

/-- {name}`withoutQuery` always clears the {lit}`query` field. -/
theorem withoutQuery_query (u : Url) : u.withoutQuery.query = none := rfl

/-- {name}`withoutQuery` is idempotent. -/
theorem withoutQuery_idempotent (u : Url) :
    u.withoutQuery.withoutQuery = u.withoutQuery := rfl

/-- {name}`withoutFragment` always clears the {lit}`fragment` field. -/
theorem withoutFragment_fragment (u : Url) : u.withoutFragment.fragment = none := rfl

/-- {name}`withoutFragment` is idempotent. -/
theorem withoutFragment_idempotent (u : Url) :
    u.withoutFragment.withoutFragment = u.withoutFragment := rfl

/-- A URL is cannot-be-a-base if and only if {name}`pathSegments` returns {lit}`none`. -/
theorem cannotBeABase_iff_pathSegments_none (u : Url) :
    u.cannotBeABase = true ↔ u.pathSegments = none := by
  cases hp : u.path <;> simp [cannotBeABase, pathSegments, hp]

/-- {name}`hasAuthority` holds identically to {lit}`u.host.isSome`. -/
theorem hasAuthority_iff_host_isSome (u : Url) :
    u.hasAuthority = u.host.isSome := rfl

/-- When an explicit port is set on a {name}`Url`, {name}`portOrKnownDefault` returns that port. -/
theorem portOrKnownDefault_of_some (u : Url) {p : UInt16} (h : u.port = some p) :
    u.portOrKnownDefault = some p := by
  simp [portOrKnownDefault, h]

/-- Setting an explicit port via {name}`setPort` always causes {name}`portOrKnownDefault` to return
that port, even when it equals the scheme's default port and is normalized to {lit}`none`. -/
theorem portOrKnownDefault_of_setPort {u u' : Url} {p : UInt16}
    (h : u.setPort (some p) = .ok u') :
    u'.portOrKnownDefault = some p := by
  unfold setPort at h
  by_cases hc : u.cannotHaveUsernamePasswordPort = true
  · simp [hc] at h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hd : (defaultPortForScheme u.scheme == some p) = true
    · simp only [hd, ↓reduceIte, Except.ok.injEq] at h
      subst h
      unfold portOrKnownDefault
      exact beq_iff_eq.mp hd
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      rfl

/-- Every {lit}`file:` URL has an opaque security origin. -/
theorem origin_file {u : Url} (h : u.scheme = "file") :
    u.origin = .opaque := by
  simp [origin, tupleOriginDirect, h]

/-- Serializing with {lit}`excludeFragment = true` agrees with serializing {name}`withoutFragment`. -/
theorem format_excludeFragment_eq (u : Url) :
    u.format true = u.withoutFragment.format false := by
  unfold format withoutFragment includesCredentials pathname
  rfl

/-- Clearing the fragment via {name}`setFragment` is identical to {name}`withoutFragment`. -/
theorem setFragment_none_eq_withoutFragment (u : Url) :
    u.setFragment none = u.withoutFragment := rfl

/-- Clearing the query via {name}`setQuery` is identical to {name}`withoutQuery`. -/
theorem setQuery_none_eq_withoutQuery (u : Url) :
    u.setQuery none = u.withoutQuery := rfl

/-- Clearing the query via {name}`setSearch` with {lit}`""` equals {name}`withoutQuery`. -/
theorem setSearch_empty_eq_withoutQuery (u : Url) :
    u.setSearch "" = u.withoutQuery := rfl

/-- Clearing the fragment via {name}`setHash` with {lit}`""` equals {name}`withoutFragment`. -/
theorem setHash_empty_eq_withoutFragment (u : Url) :
    u.setHash "" = u.withoutFragment := rfl

/-- {name}`search` is empty after {name}`withoutQuery`. -/
theorem search_withoutQuery (u : Url) : u.withoutQuery.search = "" := rfl

/-- {name}`hash` is empty after {name}`withoutFragment`. -/
theorem hash_withoutFragment (u : Url) : u.withoutFragment.hash = "" := rfl

/-- {name}`queryPairs` is empty after {name}`withoutQuery`. -/
theorem queryPairs_withoutQuery (u : Url) : u.withoutQuery.queryPairs = [] := rfl

/-- Setting the pathname on a cannot-be-a-base URL is a no-op. -/
theorem setPathname_of_cannotBeABase (u : Url) (h : u.cannotBeABase = true) (p : String) :
    u.setPathname p = u := by
  simp [setPathname, h]

/-- Setting the host on a cannot-be-a-base URL fails with {name}`ParseError.setHostOnCannotBeABaseUrl`. -/
theorem setHost_of_cannotBeABase (u : Url) (h : u.cannotBeABase = true) (newHost : String) :
    u.setHost newHost = .error .setHostOnCannotBeABaseUrl := by
  simp [setHost, h]

/-- Setting the hostname on a cannot-be-a-base URL fails with {name}`ParseError.setHostOnCannotBeABaseUrl`. -/
theorem setHostname_of_cannotBeABase (u : Url) (h : u.cannotBeABase = true) (newHostname : String) :
    u.setHostname newHostname = .error .setHostOnCannotBeABaseUrl := by
  simp [setHostname, h]

/-- Default {name}`ParseOptions` parses identically to {name}`Url.parse`. -/
theorem ParseOptions.parse_default (input : String) :
    Url.options.parse input = Url.parse input := rfl

/-- {name}`ParseOptions.withBaseUrl` parses identically to {name}`Url.parseWithBase`. -/
theorem ParseOptions.parse_withBaseUrl (base : Url) (input : String) :
    (Url.options.withBaseUrl base).parse input = Url.parseWithBase base input := rfl

/-- Converting a {name}`Path` to a {name}`PathAcc` and back is an exact round-trip. -/
theorem PathAcc.toPath_ofPath (p : Path) : (PathAcc.ofPath p).toPath = p := by
  cases p with
  | «opaque» raw =>
    simp [PathAcc.ofPath, PathAcc.toPath, List.reverse_reverse, String.ofList_toList]
  | segments segs =>
    simp [PathAcc.ofPath, PathAcc.toPath]

/-- Converting a {name}`Url` to a {name}`WorkingUrl` and back is an exact round-trip. -/
theorem WorkingUrl.toUrl_ofUrl (u : Url) : (WorkingUrl.ofUrl u).toUrl = u := by
  rcases u with ⟨scheme, username, password, host, port, path, query, fragment⟩
  unfold WorkingUrl.ofUrl WorkingUrl.toUrl
  dsimp only
  have hpath := PathAcc.toPath_ofPath path
  have hq : Option.map (fun cs => String.ofList cs.reverse) (Option.map (fun s => s.toList.reverse) query) = query := by
    cases query <;> simp [List.reverse_reverse, String.ofList_toList]
  have hf : Option.map (fun cs => String.ofList cs.reverse) (Option.map (fun s => s.toList.reverse) fragment) = fragment := by
    cases fragment <;> simp [List.reverse_reverse, String.ofList_toList]
  simp [List.reverse_reverse, String.ofList_toList, hpath, hq, hf]

end Url
