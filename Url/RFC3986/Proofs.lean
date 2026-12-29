module

public import Url.RFC3986.Resolve

@[expose] public section

namespace Url.RFC3986

/-!
# Formal Properties of RFC 3986 / RFC 3987 Operations

Machine-checked theorems establishing fragment stripping idempotence, structural
parse/format round-tripping, normalization invariants (including {lit}`'#'`-freedom
of {name}`normalizeBase`), reference resolution laws, and soundness and
monotonicity of strict RFC 3986 and RFC 3987 parsers.
-/

private theorem splitOnceGo_fst_no_sep {sep : Char} {before cs : List Char} {a b : String}
    (hb : sep ∉ before) (h : splitOnceGo sep before cs = some (a, b)) :
    sep ∉ a.toList := by
  induction cs generalizing before with
  | nil => simp [splitOnceGo] at h
  | cons c rest ih =>
    unfold splitOnceGo at h
    by_cases hc : c = sep
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      rw [String.toList_ofList]
      intro hm
      exact hb (List.mem_reverse.mp hm)
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at h
      exact ih
        (by
          intro hm
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact hc rfl
          · exact hb hm)
        h

private theorem splitOnceGo_none_of_not_mem {sep : Char} {before cs : List Char}
    (hno : sep ∉ cs) : splitOnceGo sep before cs = none := by
  induction cs generalizing before with
  | nil => rfl
  | cons c rest ih =>
    have hc : c ≠ sep := fun h => hno (h ▸ List.mem_cons_self)
    have hrest : sep ∉ rest := fun h => hno (List.mem_cons_of_mem _ h)
    simp only [splitOnceGo, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem splitOnceGo_reconstruct {sep : Char} {before cs : List Char} {a b : String}
    (h : splitOnceGo sep before cs = some (a, b)) :
    a.toList ++ sep :: b.toList = before.reverse ++ cs := by
  induction cs generalizing before with
  | nil => simp [splitOnceGo] at h
  | cons c rest ih =>
    unfold splitOnceGo at h
    by_cases hc : c = sep
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at h
      have hrec := ih h
      simpa [List.reverse_cons, List.append_assoc] using hrec

private theorem splitOnce_reconstruct_list {s a b : String} {sep : Char}
    (h : splitOnce s sep = some (a, b)) :
    a.toList ++ sep :: b.toList = s.toList := by
  have hrec := splitOnceGo_reconstruct h
  simpa using hrec

private theorem splitOnce_no_char {s a b : String} {sep x : Char}
    (hx : x ∉ s.toList) (h : splitOnce s sep = some (a, b)) :
    x ∉ a.toList ∧ x ∉ b.toList := by
  have hrec := splitOnce_reconstruct_list h
  rw [← hrec] at hx
  constructor
  · intro ha
    exact hx (List.mem_append_left _ ha)
  · intro hb
    exact hx (List.mem_append_right _ (List.mem_cons_of_mem _ hb))

private theorem string_eq_of_toList_eq {s1 s2 : String} (h : s1.toList = s2.toList) : s1 = s2 := by
  have h1 := String.ofList_toList (s := s1)
  have h2 := String.ofList_toList (s := s2)
  rw [← h1, ← h2, h]

private theorem splitOnce_reconstruct {s a b : String} {sep : Char}
    (h : splitOnce s sep = some (a, b)) :
    a ++ String.singleton sep ++ b = s := by
  apply string_eq_of_toList_eq
  have hrec := splitOnce_reconstruct_list h
  simpa [String.toList_append, String.toList_singleton, List.append_assoc] using hrec

/-- {name}`stripFragment` always produces a string containing no {lit}`'#'` character. -/
theorem stripFragment_no_hash (s : String) : '#' ∉ (stripFragment s).toList := by
  unfold stripFragment splitFragment
  cases h : splitOnce s '#' with
  | none =>
    intro hmem
    unfold splitOnce at h
    have hcontra : ∀ (before cs : List Char), '#' ∈ cs → splitOnceGo '#' before cs ≠ none := by
      intro before cs hm
      induction cs generalizing before with
      | nil => cases hm
      | cons c rest ih =>
        unfold splitOnceGo
        by_cases hc : c = '#'
        · subst hc; simp
        · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
          cases hm with
          | head => exact absurd rfl hc
          | tail _ hmr => exact ih (c :: before) hmr
    exact hcontra [] s.toList hmem h
  | some p =>
    rcases p with ⟨a, b⟩
    exact splitOnceGo_fst_no_sep (by simp) h

/-- {name}`stripFragment` leaves strings containing no {lit}`'#'` unchanged. -/
theorem stripFragment_of_no_hash {s : String} (hno : '#' ∉ s.toList) :
    stripFragment s = s := by
  unfold stripFragment splitFragment splitOnce
  rw [splitOnceGo_none_of_not_mem hno]

/-- {name}`stripFragment` is idempotent on all strings. -/
theorem stripFragment_idempotent (s : String) :
    stripFragment (stripFragment s) = stripFragment s :=
  stripFragment_of_no_hash (stripFragment_no_hash s)

/-- The first component of {name}`splitFragment` is definitionally {name}`stripFragment`. -/
theorem splitFragment_fst_eq_stripFragment (s : String) :
    (splitFragment s).1 = stripFragment s := rfl

private theorem toAsciiLowerChar_idempotent (c : Char) :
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

private theorem toAsciiLower_idempotent (s : String) :
    toAsciiLower (toAsciiLower s) = toAsciiLower s := by
  unfold toAsciiLower
  rw [String.toList_ofList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact toAsciiLowerChar_idempotent c

/-- {name}`removeDotSegments` preserves the empty path. -/
theorem removeDotSegments_empty : removeDotSegments "" = "" := rfl

/-- Parsing the empty string produces the empty {name}`Reference`. -/
theorem parse_empty : parse "" = {} := rfl

/-- Formatting the empty {name}`Reference` produces the empty string. -/
theorem format_empty : format {} = "" := rfl

/-- Normalizing the empty {name}`Reference` produces the empty {name}`Reference`. -/
theorem normalizeReference_empty : normalizeReference {} = {} := rfl

/-- Normalizing the empty string produces the empty string. -/
theorem normalize_empty : normalize "" = "" := rfl

/-- {name}`normalizeBase` preserves the empty string. -/
theorem normalizeBase_empty : normalizeBase "" = "" := rfl

/-- Resolving the empty reference against the empty base produces the empty {name}`Reference`. -/
theorem resolveReference_empty_empty : resolveReference {} {} = {} := rfl

/-- Resolving the empty string against the empty string produces the empty string. -/
theorem resolve_empty_empty : resolve "" "" = "" := rfl

/-- {name}`Reference.withoutFragment` always clears the {lit}`fragment` field. -/
theorem withoutFragment_fragment (u : Reference) : u.withoutFragment.fragment = none := rfl

/-- {name}`Reference.withoutQuery` always clears the {lit}`query` field. -/
theorem withoutQuery_query (u : Reference) : u.withoutQuery.query = none := rfl

/-- {name}`Reference.withoutFragment` is idempotent. -/
theorem withoutFragment_idempotent (u : Reference) :
    u.withoutFragment.withoutFragment = u.withoutFragment := rfl

/-- {name}`Reference.withoutQuery` is idempotent. -/
theorem withoutQuery_idempotent (u : Reference) :
    u.withoutQuery.withoutQuery = u.withoutQuery := rfl

private theorem format_no_hash_of_fields (u : Reference)
    (hs : ∀ sc, u.scheme = some sc → '#' ∉ sc.toList)
    (ha : ∀ auth, u.authority = some auth → '#' ∉ auth.toList)
    (hp : '#' ∉ u.path.toList)
    (hq : ∀ q, u.query = some q → '#' ∉ q.toList)
    (hf : u.fragment = none) :
    '#' ∉ u.format.toList := by
  unfold Reference.format
  rw [hf]
  have h1 : '#' ∉ (match u.scheme with | some sc => sc ++ ":" | none => "").toList := by
    cases hsc : u.scheme with
    | none => simp
    | some sc =>
      simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨hs sc hsc, by decide⟩
  have h2 : '#' ∉ (match u.authority with | some auth => "//" ++ auth | none => "").toList := by
    cases hauth : u.authority with
    | none => simp
    | some auth =>
      simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨by decide, ha auth hauth⟩
  have h4 : '#' ∉ (match u.query with | some q => "?" ++ q | none => "").toList := by
    cases hqu : u.query with
    | none => simp
    | some q =>
      simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨by decide, hq q hqu⟩
  simp only [String.toList_append, List.mem_append, not_or]
  exact ⟨⟨⟨⟨h1, h2⟩, hp⟩, h4⟩, by simp⟩

/-- Stripping the fragment from a formatted fragment-free {name}`Reference` whose remaining
components contain no {lit}`'#'` leaves the formatted string unchanged. -/
theorem stripFragment_format_withoutFragment (u : Reference)
    (hs : ∀ sc, u.scheme = some sc → '#' ∉ sc.toList)
    (ha : ∀ auth, u.authority = some auth → '#' ∉ auth.toList)
    (hp : '#' ∉ u.path.toList)
    (hq : ∀ q, u.query = some q → '#' ∉ q.toList) :
    stripFragment (u.withoutFragment.format) = u.withoutFragment.format := by
  apply stripFragment_of_no_hash
  exact format_no_hash_of_fields u.withoutFragment hs ha hp hq rfl

private theorem prefix_double_slash_reconstruct {s : String} (hp : hasPrefix s "//" = true) :
    "//" ++ dropChars s 2 = s := by
  unfold hasPrefix at hp
  apply string_eq_of_toList_eq
  simp only [String.toList_append, dropChars, String.toList_ofList]
  cases hl : s.toList with
  | nil => simp [hl] at hp
  | cons c1 t1 =>
    cases t1 with
    | nil => simp [hl] at hp
    | cons c2 t2 =>
      rw [hl] at hp
      have h1 : c1 = '/' := by
        cases hb : ('/' == c1)
        · simp [List.isPrefixOf, hb] at hp
        · exact (beq_iff_eq.mp hb).symm
      have h2 : c2 = '/' := by
        cases hb : ('/' == c2)
        · simp [List.isPrefixOf, h1, hb] at hp
        · exact (beq_iff_eq.mp hb).symm
      subst h1 h2
      rfl

private theorem parseScheme_reconstruct {s sc r : String} (h : parseScheme s = some (sc, r)) :
    sc ++ ":" ++ r = s := by
  unfold parseScheme at h
  cases hsp : splitOnce s ':' with
  | none => simp [hsp] at h
  | some p =>
    rcases p with ⟨cand, rest⟩
    simp only [hsp] at h
    cases hcand : cand.toList with
    | nil => simp [hcand] at h
    | cons c cs =>
      simp only [hcand] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hrec := splitOnce_reconstruct hsp
        simpa [String.append_assoc] using hrec
      · simp at h

private theorem splitAuthorityPath_reconstruct (afterScheme : String) :
    let (authority, path) :=
      if hasPrefix afterScheme "//" then
        let rest := dropChars afterScheme 2
        match splitOnce rest '/' with
        | some (auth, p) => (some auth, "/" ++ p)
        | none => (some rest, "")
      else
        (none, afterScheme)
    (match authority with | some auth => "//" ++ auth | none => "") ++ path = afterScheme := by
  by_cases hp : hasPrefix afterScheme "//" = true
  · simp only [hp, ↓reduceIte]
    have hpre := prefix_double_slash_reconstruct hp
    cases hsp : splitOnce (dropChars afterScheme 2) '/' with
    | none => simpa using hpre
    | some p =>
      rcases p with ⟨a, pa⟩
      have hrec := splitOnce_reconstruct hsp
      calc
        "//" ++ a ++ ("/" ++ pa) = "//" ++ (a ++ String.singleton '/' ++ pa) := by
          simp [String.append_assoc]
        _ = "//" ++ dropChars afterScheme 2 := by rw [hrec]
        _ = afterScheme := hpre
  · simp [hp]

private theorem format_parse_step4 (scheme : Option String) (afterScheme : String)
    (query fragment : Option String) :
    let (authority, path) :=
      if hasPrefix afterScheme "//" then
        let rest := dropChars afterScheme 2
        match splitOnce rest '/' with
        | some (auth, p) => (some auth, "/" ++ p)
        | none => (some rest, "")
      else
        (none, afterScheme)
    Reference.format { scheme, authority, path, query, fragment } =
      (match scheme with | some sc => sc ++ ":" | none => "") ++
      afterScheme ++
      (match query with | some q => "?" ++ q | none => "") ++
      (match fragment with | some f => "#" ++ f | none => "") := by
  have hap := splitAuthorityPath_reconstruct afterScheme
  by_cases hp : hasPrefix afterScheme "//" = true
  · simp only [hp, ↓reduceIte] at hap ⊢
    cases hsp : splitOnce (dropChars afterScheme 2) '/' with
    | none =>
      simp only [hsp] at hap
      have hmid : "//" ++ dropChars afterScheme 2 = afterScheme := by
        simpa [String.append_empty] using hap
      simp only [Reference.format, String.append_empty]
      calc
        (match scheme with | some sc => sc ++ ":" | none => "") ++
            ("//" ++ dropChars afterScheme 2) ++
            (match query with | some q => "?" ++ q | none => "") ++
            (match fragment with | some f => "#" ++ f | none => "")
          = (match scheme with | some sc => sc ++ ":" | none => "") ++
            afterScheme ++
            (match query with | some q => "?" ++ q | none => "") ++
            (match fragment with | some f => "#" ++ f | none => "") := by
              rw [hmid]
    | some p =>
      rcases p with ⟨auth, pa⟩
      simp only [hsp] at hap
      have hmid : "//" ++ auth ++ ("/" ++ pa) = afterScheme := hap
      simp only [Reference.format]
      calc
        (match scheme with | some sc => sc ++ ":" | none => "") ++
            ("//" ++ auth) ++ ("/" ++ pa) ++
            (match query with | some q => "?" ++ q | none => "") ++
            (match fragment with | some f => "#" ++ f | none => "")
          = (match scheme with | some sc => sc ++ ":" | none => "") ++
            ("//" ++ auth ++ ("/" ++ pa)) ++
            (match query with | some q => "?" ++ q | none => "") ++
            (match fragment with | some f => "#" ++ f | none => "") := by
              simp only [String.append_assoc]
        _ = (match scheme with | some sc => sc ++ ":" | none => "") ++
            afterScheme ++
            (match query with | some q => "?" ++ q | none => "") ++
            (match fragment with | some f => "#" ++ f | none => "") := by
              rw [hmid]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, Reference.format, String.append_empty,
      String.append_assoc]
    rfl

private theorem format_parse_step3 (beforeQuery : String) (query fragment : Option String) :
    let (scheme, afterScheme) :=
      match parseScheme beforeQuery with
      | some (sc, r) => (some sc, r)
      | none => (none, beforeQuery)
    let (authority, path) :=
      if hasPrefix afterScheme "//" then
        let rest := dropChars afterScheme 2
        match splitOnce rest '/' with
        | some (auth, p) => (some auth, "/" ++ p)
        | none => (some rest, "")
      else
        (none, afterScheme)
    Reference.format { scheme, authority, path, query, fragment } =
      beforeQuery ++
      (match query with | some q => "?" ++ q | none => "") ++
      (match fragment with | some f => "#" ++ f | none => "") := by
  cases h : parseScheme beforeQuery with
  | none =>
    simpa [String.empty_append] using format_parse_step4 none beforeQuery query fragment
  | some p =>
    rcases p with ⟨sc, r⟩
    have hrec := parseScheme_reconstruct h
    simpa [hrec, String.append_assoc] using format_parse_step4 (some sc) r query fragment

private theorem format_parse_step2 (beforeFrag : String) (fragment : Option String) :
    let (beforeQuery, query) :=
      match splitOnce beforeFrag '?' with
      | some (b, q) => (b, some q)
      | none => (beforeFrag, none)
    let (scheme, afterScheme) :=
      match parseScheme beforeQuery with
      | some (sc, r) => (some sc, r)
      | none => (none, beforeQuery)
    let (authority, path) :=
      if hasPrefix afterScheme "//" then
        let rest := dropChars afterScheme 2
        match splitOnce rest '/' with
        | some (auth, p) => (some auth, "/" ++ p)
        | none => (some rest, "")
      else
        (none, afterScheme)
    Reference.format { scheme, authority, path, query, fragment } =
      beforeFrag ++ (match fragment with | some f => "#" ++ f | none => "") := by
  cases h : splitOnce beforeFrag '?' with
  | none =>
    simpa [String.append_empty] using format_parse_step3 beforeFrag none fragment
  | some p =>
    rcases p with ⟨b, q⟩
    have hrec := splitOnce_reconstruct h
    have hrec' : b ++ ("?" ++ q) = beforeFrag := by simpa [String.append_assoc] using hrec
    simpa [hrec', String.append_assoc] using format_parse_step3 b (some q) fragment

/-- Infallible RFC 3986 decomposition and recomposition form an exact round-trip on all strings. -/
theorem format_parse (s : String) : (parse s).format = s := by
  unfold parse splitFragment
  cases h : splitOnce s '#' with
  | none =>
    dsimp only
    have h2 := format_parse_step2 s none
    rw [String.append_empty] at h2
    exact h2
  | some p =>
    rcases p with ⟨base, frag⟩
    dsimp only
    have h2 := format_parse_step2 base (some frag)
    have hrec := splitOnce_reconstruct h
    have hrec' : base ++ ("#" ++ frag) = s := by simpa [String.append_assoc] using hrec
    rw [hrec'] at h2
    exact h2

/-!
## {lit}`normalizeBase` Hash-Freedom Invariant
-/

private theorem toAsciiLowerChar_ne_hash {c : Char} (hc : c ≠ '#') :
    toAsciiLowerChar c ≠ '#' := by
  unfold toAsciiLowerChar
  split
  · rename_i h
    have h1 : 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h
      exact h
    intro heq
    have hval := congrArg Char.toNat heq
    have hvalid : Nat.IsValidChar (c.val.toNat + 32) := Or.inl (by omega)
    have hhash : '#'.toNat = 35 := rfl
    rw [hhash] at hval
    have hleft : (Char.ofNat (c.toNat + 32)).toNat = c.val.toNat + 32 := by
      simp only [Char.ofNat, Char.toNat, hvalid, ↓reduceDIte, Char.ofNatAux]
      rfl
    rw [hleft] at hval
    omega
  · exact hc

private theorem hexCharUpper_ne_hash (n : Nat) : hexCharUpper n ≠ '#' := by
  unfold hexCharUpper
  have h0 : '0'.toNat = 48 := rfl
  have hA : 'A'.toNat = 65 := rfl
  have hhash : '#'.toNat = 35 := rfl
  split
  · rename_i h
    intro heq
    have hval := congrArg Char.toNat heq
    rw [h0, hhash] at hval
    have hvalid : Nat.IsValidChar (48 + n) := Or.inl (by omega)
    have hleft : (Char.ofNat (48 + n)).toNat = 48 + n := by
      simp only [Char.ofNat, Char.toNat, hvalid, ↓reduceDIte, Char.ofNatAux]
      rfl
    rw [hleft] at hval
    omega
  · intro heq
    have hval := congrArg Char.toNat heq
    rw [hA, hhash] at hval
    by_cases hvalid : Nat.IsValidChar (65 + (n - 10))
    · have hleft : (Char.ofNat (65 + (n - 10))).toNat = 65 + (n - 10) := by
        simp only [Char.ofNat, Char.toNat, hvalid, ↓reduceDIte, Char.ofNatAux]
        rfl
      rw [hleft] at hval
      omega
    · have hleft : (Char.ofNat (65 + (n - 10))).toNat = 0 := by
        simp only [Char.ofNat, Char.toNat, hvalid, ↓reduceDIte]
        rfl
      rw [hleft] at hval
      omega

private theorem unreservedByte_ne_hash {b : UInt8} (hb : isUnreservedByte b = true) :
    Char.ofNat b.toNat ≠ '#' := by
  intro heq
  have hval := congrArg Char.toNat heq
  have hbound : b.toNat < 256 := b.toBitVec.isLt
  have hvalid : Nat.IsValidChar b.toNat := Or.inl (by omega)
  have hhash : '#'.toNat = 35 := rfl
  have hleft : (Char.ofNat b.toNat).toNat = b.toNat := by
    simp only [Char.ofNat, Char.toNat, hvalid, ↓reduceDIte, Char.ofNatAux]
    rfl
  rw [hleft, hhash] at hval
  have hb35 : b = 35 := UInt8.toNat_inj.mp hval
  subst hb35
  simp [isUnreservedByte] at hb

private theorem normalizePercentCharsGo_no_hash (lh : Bool) (acc cs : List Char)
    (hacc : '#' ∉ acc) (hcs : '#' ∉ cs) :
    '#' ∉ normalizePercentCharsGo lh acc cs := by
  fun_induction normalizePercentCharsGo lh acc cs with
  | case1 acc =>
    intro hm
    exact hacc (List.mem_reverse.mp hm)
  | case2 acc h1 h2 rest v1 v2 hv1 hv2 b hunres c c' ih =>
    have hrest : '#' ∉ rest := fun hm =>
      hcs (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    have hc : c ≠ '#' := unreservedByte_ne_hash hunres
    have hc' : c' ≠ '#' := by
      cases lh
      · exact hc
      · exact toAsciiLowerChar_ne_hash hc
    apply ih _ hrest
    simp only [List.mem_cons, not_or]
    exact ⟨hc'.symm, hacc⟩
  | case3 acc h1 h2 rest v1 v2 hv1 hv2 b _ ih =>
    have hrest : '#' ∉ rest := fun hm =>
      hcs (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    apply ih _ hrest
    simp only [List.mem_cons, not_or]
    exact ⟨(hexCharUpper_ne_hash _).symm, (hexCharUpper_ne_hash _).symm, by decide, hacc⟩
  | case4 acc h1 h2 rest _ ih =>
    have hrest : '#' ∉ h1 :: h2 :: rest := fun hm => hcs (List.mem_cons_of_mem _ hm)
    apply ih _ hrest
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, hacc⟩
  | case5 acc c rest _ c' ih =>
    have hc : c ≠ '#' := fun heq => hcs (heq ▸ List.mem_cons_self)
    have hrest : '#' ∉ rest := fun hm => hcs (List.mem_cons_of_mem _ hm)
    have hc' : c' ≠ '#' := by
      cases lh
      · exact hc
      · exact toAsciiLowerChar_ne_hash hc
    apply ih _ hrest
    simp only [List.mem_cons, not_or]
    exact ⟨hc'.symm, hacc⟩

private theorem normalizePercentChars_no_hash (lh : Bool) (cs : List Char) (h : '#' ∉ cs) :
    '#' ∉ normalizePercentChars lh cs :=
  normalizePercentCharsGo_no_hash lh [] cs (by simp) h

private theorem normalizePercent_no_hash {s : String} (lh : Bool) (h : '#' ∉ s.toList) :
    '#' ∉ (normalizePercent s lh).toList := by
  unfold normalizePercent
  rw [String.toList_ofList]
  exact normalizePercentChars_no_hash lh s.toList h

private theorem toAsciiLower_no_hash {s : String} (h : '#' ∉ s.toList) :
    '#' ∉ (toAsciiLower s).toList := by
  unfold toAsciiLower
  rw [String.toList_ofList, List.mem_map]
  rintro ⟨c, hcmem, hceq⟩
  have hne : c ≠ '#' := fun hc => h (hc ▸ hcmem)
  exact toAsciiLowerChar_ne_hash hne hceq

private theorem takeUntilSlash_no_hash (acc inp : List Char)
    (ha : '#' ∉ acc) (hi : '#' ∉ inp) :
    '#' ∉ (takeUntilSlash acc inp).1 ∧ '#' ∉ (takeUntilSlash acc inp).2 := by
  fun_induction takeUntilSlash acc inp with
  | case1 acc =>
    exact ⟨by simpa using ha, by simp⟩
  | case2 acc rest =>
    exact ⟨by simpa using ha, hi⟩
  | case3 acc c rest _ ih =>
    have hcne : c ≠ '#' := fun heq => hi (heq ▸ List.mem_cons_self)
    have hrest : '#' ∉ rest := fun hm => hi (List.mem_cons_of_mem _ hm)
    have ha' : '#' ∉ c :: acc := by
      simp only [List.mem_cons, not_or]
      exact ⟨hcne.symm, ha⟩
    exact ih ha' hrest

private theorem removeDotSegments_step_no_hash (fuel : Nat) (inp : List Char)
    (out : List (List Char)) (hi : '#' ∉ inp) (ho : ∀ seg ∈ out, '#' ∉ seg) :
    '#' ∉ (removeDotSegments.step fuel inp out).toList := by
  fun_induction removeDotSegments.step fuel inp out with
  | case1 inp out =>
    rw [String.toList_ofList, List.mem_flatten]
    rintro ⟨seg, hseg, hhash⟩
    exact ho seg (List.mem_reverse.mp hseg) hhash
  | case2 fuel' out =>
    rw [String.toList_ofList, List.mem_flatten]
    rintro ⟨seg, hseg, hhash⟩
    exact ho seg (List.mem_reverse.mp hseg) hhash
  | case3 fuel' rest out ih =>
    apply ih _ ho
    intro hm
    exact hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
  | case4 fuel' rest out ih =>
    apply ih _ ho
    intro hm
    exact hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  | case5 fuel' rest out ih =>
    apply ih _ ho
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, fun hm =>
      hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))⟩
  | case6 fuel' out ih =>
    exact ih (by decide) ho
  | case7 out fuel' rest out' ih =>
    apply ih
    · simp only [List.mem_cons, not_or]
      exact ⟨by decide, fun hm =>
        hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))⟩
    · change ∀ seg ∈ (match out with | [] => [] | _ :: tl => tl), '#' ∉ seg
      clear out' ih
      cases out with
      | nil => intro _ hm; cases hm
      | cons _ tl => intro seg hseg; exact ho seg (List.mem_cons_of_mem _ hseg)
  | case8 out fuel' out' ih =>
    apply ih (by decide)
    change ∀ seg ∈ (match out with | [] => [] | _ :: tl => tl), '#' ∉ seg
    clear out' ih
    cases out with
    | nil => intro _ hm; cases hm
    | cons _ tl => intro seg hseg; exact ho seg (List.mem_cons_of_mem _ hseg)
  | case9 fuel' out ih =>
    exact ih (by simp) ho
  | case10 fuel' out ih =>
    exact ih (by simp) ho
  | case11 out fuel' rest _ _ _ _ segBody rem htu ih =>
    have hrest : '#' ∉ rest := fun hm => hi (List.mem_cons_of_mem _ hm)
    have hpair := takeUntilSlash_no_hash [] rest (by simp) hrest
    rw [htu] at hpair
    apply ih hpair.2
    intro seg hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp only [List.mem_cons, not_or]
      exact ⟨by decide, hpair.1⟩
    · exact ho seg hm
  | case12 out fuel' c rest _ _ _ _ _ _ _ _ _ segBody rem htu ih =>
    have hc : c ≠ '#' := fun heq => hi (heq ▸ List.mem_cons_self)
    have hrest : '#' ∉ rest := fun hm => hi (List.mem_cons_of_mem _ hm)
    have hpair := takeUntilSlash_no_hash [c] rest (by simp [hc.symm]) hrest
    rw [htu] at hpair
    apply ih hpair.2
    intro seg hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hpair.1
    · exact ho seg hm

private theorem removeDotSegments_no_hash {s : String} (h : '#' ∉ s.toList) :
    '#' ∉ (removeDotSegments s).toList := by
  unfold removeDotSegments
  exact removeDotSegments_step_no_hash (s.toList.length + 4) s.toList [] h (by simp)

private theorem splitHostPort_no_hash {hp : String} (h : '#' ∉ hp.toList) :
    '#' ∉ (splitHostPort hp).1.toList ∧
    (∀ p, (splitHostPort hp).2 = some p → '#' ∉ p.toList) := by
  unfold splitHostPort
  split
  · rename_i rest hlist
    cases hsp : splitOnceGo ']' ['['] rest with
    | none =>
      exact ⟨h, by intro _ hn; cases hn⟩
    | some p =>
      rcases p with ⟨bp, ac⟩
      have hrec := splitOnceGo_reconstruct hsp
      have hno : '#' ∉ bp.toList ∧ '#' ∉ ac.toList := by
        have hhp : '#' ∉ '[' :: rest := hlist ▸ h
        have hrev : (['['] : List Char).reverse ++ rest = '[' :: rest := rfl
        rw [hrev] at hrec
        rw [← hrec] at hhp
        exact ⟨fun hm => hhp (List.mem_append_left _ hm),
          fun hm => hhp (List.mem_append_right _ (List.mem_cons_of_mem _ hm))⟩
      have hhost : '#' ∉ (bp ++ "]").toList := by
        simp only [String.toList_append, List.mem_append, not_or]
        exact ⟨hno.1, by decide⟩
      dsimp only
      split
      · rename_i portChars hac
        refine ⟨hhost, ?_⟩
        intro port hpeq
        simp only [Option.some.injEq] at hpeq
        subst hpeq
        rw [String.toList_ofList]
        intro hm
        exact hno.2 (hac ▸ List.mem_cons_of_mem _ hm)
      · exact ⟨hhost, by intro _ hn; cases hn⟩
  · cases hsp : splitOnce hp ':' with
    | none => exact ⟨h, by intro _ hn; cases hn⟩
    | some p =>
      rcases p with ⟨h', p'⟩
      have ⟨hh', hp'⟩ := splitOnce_no_char h hsp
      exact ⟨hh', by intro q hq; cases hq; exact hp'⟩

private theorem normalizeAuthority_hostport_no_hash (sc : Option String)
    {userinfoPrefix hostport : String} (hui : '#' ∉ userinfoPrefix.toList)
    (hhp : '#' ∉ hostport.toList) :
    let (rawHost, port?) := splitHostPort hostport
    let normHost := normalizePercent rawHost true
    let portSuffix :=
      match port? with
      | none => ""
      | some p =>
        let isDefault :=
          match defaultPort? sc, canonicalPortDigits p with
          | some dp, some cp => dp == cp
          | _, _ => false
        if p.isEmpty || isDefault then ""
        else ":" ++ p
    '#' ∉ (userinfoPrefix ++ normHost ++ portSuffix).toList := by
  have hsh := splitHostPort_no_hash hhp
  cases hshp : splitHostPort hostport with
  | mk rawHost port? =>
    rw [hshp] at hsh
    dsimp only at hsh ⊢
    have hnormHost : '#' ∉ (normalizePercent rawHost true).toList :=
      normalizePercent_no_hash true hsh.1
    have hportSuf : '#' ∉ (match port? with
        | none => ""
        | some p =>
          let isDefault :=
            match defaultPort? sc, canonicalPortDigits p with
            | some dp, some cp => dp == cp
            | _, _ => false
          if p.isEmpty || isDefault then ""
          else ":" ++ p).toList := by
      cases port? with
      | none => simp
      | some p =>
        dsimp only
        generalize
          (match defaultPort? sc, canonicalPortDigits p with
            | some dp, some cp => dp == cp
            | _, _ => false) = isDef
        by_cases hcond : (p.isEmpty || isDef) = true
        · simp [hcond]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, String.toList_append,
            List.mem_append, not_or]
          exact ⟨by decide, hsh.2 p rfl⟩
    simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨⟨hui, hnormHost⟩, hportSuf⟩

private theorem normalizeAuthority_no_hash (sc : Option String) {auth : String}
    (h : '#' ∉ auth.toList) : '#' ∉ (normalizeAuthority sc auth).toList := by
  unfold normalizeAuthority
  cases hsp : splitOnce auth '@' with
  | none =>
    exact normalizeAuthority_hostport_no_hash sc (by simp) h
  | some p =>
    rcases p with ⟨ui, hp⟩
    have ⟨h1, h2⟩ := splitOnce_no_char h hsp
    have hui : '#' ∉ (normalizePercent ui false ++ "@").toList := by
      simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨normalizePercent_no_hash false h1, by decide⟩
    exact normalizeAuthority_hostport_no_hash sc hui h2

private theorem parse_no_hash_step3 (scheme : Option String) {afterScheme : String}
    (query : Option String)
    (hscm : ∀ sc, scheme = some sc → '#' ∉ sc.toList)
    (has : '#' ∉ afterScheme.toList)
    (hq : ∀ q, query = some q → '#' ∉ q.toList) :
    let (authority, path) :=
      if hasPrefix afterScheme "//" then
        let rest := dropChars afterScheme 2
        match splitOnce rest '/' with
        | some (auth, p) => (some auth, "/" ++ p)
        | none => (some rest, "")
      else
        (none, afterScheme)
    (∀ sc, ({ scheme, authority, path, query, fragment := none } : Reference).scheme = some sc →
      '#' ∉ sc.toList) ∧
    (∀ auth, ({ scheme, authority, path, query, fragment := none } : Reference).authority = some auth →
      '#' ∉ auth.toList) ∧
    ('#' ∉ ({ scheme, authority, path, query, fragment := none } : Reference).path.toList) ∧
    (∀ q, ({ scheme, authority, path, query, fragment := none } : Reference).query = some q →
      '#' ∉ q.toList) ∧
    ({ scheme, authority, path, query, fragment := none } : Reference).fragment = none := by
  by_cases hp : hasPrefix afterScheme "//" = true
  · simp only [hp, ↓reduceIte]
    have hrest : '#' ∉ (dropChars afterScheme 2).toList := by
      unfold dropChars
      rw [String.toList_ofList]
      intro hm
      exact has (List.mem_of_mem_drop hm)
    cases hsp : splitOnce (dropChars afterScheme 2) '/' with
    | none =>
      dsimp only
      refine ⟨hscm, ?_, by simp, hq, trivial⟩
      intro a ha
      cases ha
      exact hrest
    | some p =>
      rcases p with ⟨a, pa⟩
      dsimp only
      have ⟨h1, h2⟩ := splitOnce_no_char hrest hsp
      refine ⟨hscm, ?_, ?_, hq, trivial⟩
      · intro a0 ha0
        cases ha0
        exact h1
      · simp only [String.toList_append, List.mem_append, not_or]
        exact ⟨by decide, h2⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hscm, (by intro _ hn; cases hn), has, hq, trivial⟩

private theorem parse_no_hash_step2 {beforeQuery : String} (query : Option String)
    (hbq : '#' ∉ beforeQuery.toList) (hq : ∀ q, query = some q → '#' ∉ q.toList) :
    let (scheme, afterScheme) :=
      match parseScheme beforeQuery with
      | some (sc, r) => (some sc, r)
      | none => (none, beforeQuery)
    let (authority, path) :=
      if hasPrefix afterScheme "//" then
        let rest := dropChars afterScheme 2
        match splitOnce rest '/' with
        | some (auth, p) => (some auth, "/" ++ p)
        | none => (some rest, "")
      else
        (none, afterScheme)
    (∀ sc, ({ scheme, authority, path, query, fragment := none } : Reference).scheme = some sc →
      '#' ∉ sc.toList) ∧
    (∀ auth, ({ scheme, authority, path, query, fragment := none } : Reference).authority = some auth →
      '#' ∉ auth.toList) ∧
    ('#' ∉ ({ scheme, authority, path, query, fragment := none } : Reference).path.toList) ∧
    (∀ q, ({ scheme, authority, path, query, fragment := none } : Reference).query = some q →
      '#' ∉ q.toList) ∧
    ({ scheme, authority, path, query, fragment := none } : Reference).fragment = none := by
  cases hps : parseScheme beforeQuery with
  | none =>
    exact parse_no_hash_step3 none query (by intro _ hn; cases hn) hbq hq
  | some p =>
    rcases p with ⟨sc, r⟩
    have hrec := parseScheme_reconstruct hps
    have hbq' := hbq
    rw [← hrec] at hbq'
    simp only [String.toList_append, List.mem_append, not_or] at hbq'
    exact parse_no_hash_step3 (some sc) query
      (by intro sc0 h0; cases h0; exact hbq'.1.1) hbq'.2 hq

private theorem parse_no_hash {s : String} (h : '#' ∉ s.toList) :
    (∀ sc, (parse s).scheme = some sc → '#' ∉ sc.toList) ∧
    (∀ auth, (parse s).authority = some auth → '#' ∉ auth.toList) ∧
    ('#' ∉ (parse s).path.toList) ∧
    (∀ q, (parse s).query = some q → '#' ∉ q.toList) ∧
    (parse s).fragment = none := by
  unfold parse
  have hsf : splitFragment s = (s, none) := by
    unfold splitFragment splitOnce
    rw [splitOnceGo_none_of_not_mem h]
  rw [hsf]
  dsimp only
  cases hsp : splitOnce s '?' with
  | none =>
    exact parse_no_hash_step2 none h (by intro _ hn; cases hn)
  | some p =>
    rcases p with ⟨b, q⟩
    have ⟨hb, hq⟩ := splitOnce_no_char h hsp
    exact parse_no_hash_step2 (some q) hb (by intro q0 h0; cases h0; exact hq)

/-- {name}`normalizeBase` never introduces a {lit}`'#'` character. -/
theorem normalizeBase_no_hash (s : String) : '#' ∉ (normalizeBase s).toList := by
  unfold normalizeBase normalize normalizeReference
  have h0 : '#' ∉ (stripFragment s).toList := stripFragment_no_hash s
  have ⟨hs, ha, hp, hq, hf⟩ := parse_no_hash h0
  generalize parse (stripFragment s) = u at hs ha hp hq hf ⊢
  apply format_no_hash_of_fields
  · intro sc hsc
    cases h1 : u.scheme with
    | none => simp [h1] at hsc
    | some sc0 =>
      simp only [h1, Option.map_some, Option.some.injEq] at hsc
      subst hsc
      exact toAsciiLower_no_hash (hs sc0 h1)
  · intro auth hauth
    cases h1 : u.authority with
    | none => simp [h1] at hauth
    | some a0 =>
      simp only [h1, Option.map_some, Option.some.injEq] at hauth
      subst hauth
      exact normalizeAuthority_no_hash _ (ha a0 h1)
  · dsimp only
    split
    · exact removeDotSegments_no_hash (normalizePercent_no_hash false hp)
    · exact normalizePercent_no_hash false hp
  · intro q hqu
    cases h1 : u.query with
    | none => simp [h1] at hqu
    | some q0 =>
      simp only [h1, Option.map_some, Option.some.injEq] at hqu
      subst hqu
      exact normalizePercent_no_hash false (hq q0 h1)
  · exact hf

/-- Stripping any fragment from {name}`normalizeBase` is a no-op. -/
theorem stripFragment_normalizeBase (s : String) :
    stripFragment (normalizeBase s) = normalizeBase s :=
  stripFragment_of_no_hash (normalizeBase_no_hash s)

/-!
## Scheme, Resolution & Strict Parser Properties
-/

/-- {name}`isAbsolute` holds if and only if the parsed {name}`Reference` has a scheme. -/
theorem isAbsolute_parse_iff (s : String) :
    isAbsolute s = true ↔ (parse s).scheme.isSome = true := Iff.rfl

/-- Resolving a reference that specifies a scheme discards the base URI's components. -/
theorem resolveUnnormalized_with_scheme (b r : Reference) (sc : String)
    (h : r.scheme = some sc) :
    resolveUnnormalized b r =
      { scheme := some sc
        authority := r.authority
        path := removeDotSegments r.path
        query := r.query
        fragment := r.fragment } := by
  simp [resolveUnnormalized, h]

/-- Resolving an empty reference against base {lit}`b` preserves {lit}`scheme`, {lit}`authority`,
{lit}`path`, and {lit}`query` and clears {lit}`fragment`. -/
theorem resolveUnnormalized_empty_ref (b : Reference) :
    resolveUnnormalized b {} =
      { scheme := b.scheme
        authority := b.authority
        path := b.path
        query := b.query
        fragment := none } := rfl

/-- Pure RFC 3986 §5.2.2 resolution always preserves the reference's {lit}`fragment`. -/
theorem resolveUnnormalized_preserves_fragment (b r : Reference) :
    (resolveUnnormalized b r).fragment = r.fragment := by
  unfold resolveUnnormalized
  split <;> rfl

/-- Normalized RFC 3986 §5.2.2 resolution always preserves the reference's {lit}`fragment`. -/
theorem resolveReference_preserves_fragment (b r : Reference) :
    (resolveReference b r).fragment = r.fragment := by
  unfold resolveReference normalizeReference
  exact resolveUnnormalized_preserves_fragment b r

/-- Resolving a fragment-only reference against {lit}`b` replaces only {lit}`fragment`. -/
theorem resolveUnnormalized_fragment_only (b : Reference) (f : String) :
    resolveUnnormalized b { fragment := some f } = { b with fragment := some f } := rfl

/-- Resolving a query-only reference against {lit}`b` preserves {lit}`scheme`, {lit}`authority`,
and {lit}`path`, and replaces {lit}`query` and {lit}`fragment`. -/
theorem resolveUnnormalized_query_only (b : Reference) (q : String) (f : Option String) :
    resolveUnnormalized b { query := some q, fragment := f } =
      { b with query := some q, fragment := f } := rfl

/-- Resolving a scheme-less reference that specifies an authority inherits {lit}`b.scheme` and
uses the reference's authority, dot-normalized path, query, and fragment. -/
theorem resolveUnnormalized_with_authority (b r : Reference) (a : String)
    (hs : r.scheme = none) (ha : r.authority = some a) :
    resolveUnnormalized b r =
      { scheme := b.scheme
        authority := some a
        path := removeDotSegments r.path
        query := r.query
        fragment := r.fragment } := by
  simp [resolveUnnormalized, hs, ha]

/-- Resolving any reference against a base with a scheme produces a {name}`Reference` with a scheme. -/
theorem resolveReference_isSome_scheme (b r : Reference) (hb : b.scheme.isSome = true) :
    (resolveReference b r).scheme.isSome = true := by
  unfold resolveReference normalizeReference resolveUnnormalized
  dsimp only
  split
  · rename_i hrs
    simp [hrs]
  · simp [hb]

/-- When {name}`parseStrict` succeeds, it returns the exact structural decomposition {name}`parse`. -/
theorem parseStrict_eq_parse {s : String} {u : Reference}
    (h : parseStrict s = .ok u) : u = parse s := by
  unfold parseStrict at h
  cases hv : validateReference false (parse s) with
  | error e => simp [hv, Bind.bind, Except.bind] at h
  | ok _ =>
    simp only [hv, Bind.bind, Except.bind, Except.ok.injEq] at h
    exact h.symm

/-- Formatting a strictly parsed RFC 3986 {name}`Reference` reproduces the original string. -/
theorem format_of_parseStrict {s : String} {u : Reference}
    (h : parseStrict s = .ok u) : u.format = s := by
  rw [parseStrict_eq_parse h]
  exact format_parse s

/-- Success of {name}`parseStrict` implies {name}`isValidReference` is {lit}`true`. -/
theorem parseStrict_valid {s : String} {u : Reference}
    (h : parseStrict s = .ok u) : isValidReference s = true := by
  simp [isValidReference, h]

/-- When {name}`parseAbsolute` succeeds, the resulting {name}`Reference` has a scheme. -/
theorem parseAbsolute_isSome_scheme {s : String} {u : Reference}
    (h : parseAbsolute s = .ok u) : u.scheme.isSome = true := by
  unfold parseAbsolute at h
  cases hp : parseStrict s with
  | error e => simp [hp, Bind.bind, Except.bind] at h
  | ok u0 =>
    simp only [hp, Bind.bind, Except.bind] at h
    split at h
    · rename_i hs
      simp only [Except.ok.injEq] at h
      subst h
      exact hs
    · simp at h

/-- When {name}`parseAbsolute` succeeds, it returns {name}`parse`. -/
theorem parseAbsolute_eq_parse {s : String} {u : Reference}
    (h : parseAbsolute s = .ok u) : u = parse s := by
  unfold parseAbsolute at h
  cases hp : parseStrict s with
  | error e => simp [hp, Bind.bind, Except.bind] at h
  | ok u0 =>
    simp only [hp, Bind.bind, Except.bind] at h
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact parseStrict_eq_parse hp
    · simp at h

/-- Formatting a strictly parsed RFC 3986 URI reproduces the original string. -/
theorem format_of_parseAbsolute {s : String} {u : Reference}
    (h : parseAbsolute s = .ok u) : u.format = s := by
  rw [parseAbsolute_eq_parse h]
  exact format_parse s

/-- Success of {name}`parseAbsolute` implies {name}`isValidUri` is {lit}`true`. -/
theorem parseAbsolute_valid {s : String} {u : Reference}
    (h : parseAbsolute s = .ok u) : isValidUri s = true := by
  simp [isValidUri, h]

/-- When {name}`parseIriReference` succeeds, it returns {name}`parse`. -/
theorem parseIriReference_eq_parse {s : String} {u : Reference}
    (h : parseIriReference s = .ok u) : u = parse s := by
  unfold parseIriReference at h
  cases hv : validateReference true (parse s) with
  | error e => simp [hv, Bind.bind, Except.bind] at h
  | ok _ =>
    simp only [hv, Bind.bind, Except.bind, Except.ok.injEq] at h
    exact h.symm

/-- Formatting a strictly parsed RFC 3987 IRI-reference reproduces the original string. -/
theorem format_of_parseIriReference {s : String} {u : Reference}
    (h : parseIriReference s = .ok u) : u.format = s := by
  rw [parseIriReference_eq_parse h]
  exact format_parse s

/-- When {name}`parseIri` succeeds, it returns {name}`parse`. -/
theorem parseIri_eq_parse {s : String} {u : Reference}
    (h : parseIri s = .ok u) : u = parse s := by
  unfold parseIri at h
  cases hp : parseIriReference s with
  | error e => simp [hp, Bind.bind, Except.bind] at h
  | ok u0 =>
    simp only [hp, Bind.bind, Except.bind] at h
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact parseIriReference_eq_parse hp
    · simp at h

/-- Formatting a strictly parsed RFC 3987 IRI reproduces the original string. -/
theorem format_of_parseIri {s : String} {u : Reference}
    (h : parseIri s = .ok u) : u.format = s := by
  rw [parseIri_eq_parse h]
  exact format_parse s

/-- When {name}`parseIri` succeeds, the resulting {name}`Reference` has a scheme. -/
theorem parseIri_isSome_scheme {s : String} {u : Reference}
    (h : parseIri s = .ok u) : u.scheme.isSome = true := by
  unfold parseIri at h
  cases hp : parseIriReference s with
  | error e => simp [hp, Bind.bind, Except.bind] at h
  | ok u0 =>
    simp only [hp, Bind.bind, Except.bind] at h
    split at h
    · rename_i hs
      simp only [Except.ok.injEq] at h
      subst h
      exact hs
    · simp at h

/-- Success of {name}`parseIri` implies {name}`isValidIri` is {lit}`true`. -/
theorem parseIri_valid {s : String} {u : Reference}
    (h : parseIri s = .ok u) : isValidIri s = true := by
  simp [isValidIri, h]

private theorem validateCharsWithPct_mono {p q : Char → Bool}
    (hpq : ∀ c, p c = true → q c = true) :
    ∀ cs, validateCharsWithPct p cs = .ok () → validateCharsWithPct q cs = .ok () := by
  intro cs h
  fun_induction validateCharsWithPct p cs with
  | case1 => rfl
  | case2 h1 h2 rest hhex ih =>
    simp only [validateCharsWithPct, hhex, ↓reduceIte]
    exact ih h
  | case3 h1 h2 rest hhex =>
    simp at h
  | case4 rest _ =>
    simp at h
  | case5 c rest _ hne hp ih =>
    have hq := hpq c hp
    have hstep : validateCharsWithPct q (c :: rest) =
        if q c then validateCharsWithPct q rest else .error (.invalidCharacter c) := by
      conv => lhs; unfold validateCharsWithPct
      split
      · contradiction
      · rename_i heq; exact absurd (List.cons.inj heq).1 hne
      · rename_i heq; exact absurd (List.cons.inj heq).1 hne
      · rename_i heq; rcases List.cons.inj heq with ⟨rfl, rfl⟩; rfl
    rw [hstep]
    simp only [hq, ↓reduceIte]
    exact ih h
  | case6 c rest _ _ _ =>
    simp at h

private theorem validateAuthority_hostport_mono (hp : String) :
    (match hp.toList with
    | '[' :: rest =>
      match splitOnceGo ']' [] rest with
      | none => Except.error ParseError.invalidIpv6Address
      | some (inner, afterClose) => do
        if !isIpVFuture inner then
          match Ipv6Addr.parse inner with
          | .ok _ => pure ()
          | .error e => .error e
        match afterClose.toList with
        | [] => .ok ()
        | ':' :: portChars =>
          if portChars.all isAsciiDigit then .ok () else .error .invalidPort
        | _ => .error .invalidAuthority
    | _ =>
      match splitOnce hp ':' with
      | some (h, p) =>
        if !p.toList.all isAsciiDigit then .error .invalidPort
        else validateCharsWithPct (fun c => isRfc3986RegNameChar c || (false && isUcsChar c)) h.toList
      | none =>
        validateCharsWithPct (fun c => isRfc3986RegNameChar c || (false && isUcsChar c)) hp.toList) = .ok () →
    (match hp.toList with
    | '[' :: rest =>
      match splitOnceGo ']' [] rest with
      | none => Except.error ParseError.invalidIpv6Address
      | some (inner, afterClose) => do
        if !isIpVFuture inner then
          match Ipv6Addr.parse inner with
          | .ok _ => pure ()
          | .error e => .error e
        match afterClose.toList with
        | [] => .ok ()
        | ':' :: portChars =>
          if portChars.all isAsciiDigit then .ok () else .error .invalidPort
        | _ => .error .invalidAuthority
    | _ =>
      match splitOnce hp ':' with
      | some (h, p) =>
        if !p.toList.all isAsciiDigit then .error .invalidPort
        else validateCharsWithPct (fun c => isRfc3986RegNameChar c || (true && isUcsChar c)) h.toList
      | none =>
        validateCharsWithPct (fun c => isRfc3986RegNameChar c || (true && isUcsChar c)) hp.toList) = .ok () := by
  intro h
  cases hlist : hp.toList with
  | nil =>
    simp only [hlist] at h ⊢
    cases hsp : splitOnce hp ':' with
    | none =>
      simp only [hsp] at h ⊢
      exact validateCharsWithPct_mono (fun c hc => by simp_all) [] h
    | some p =>
      simp only [hsp] at h ⊢
      by_cases hdig : (!p.2.toList.all isAsciiDigit) = true
      · simp [hdig] at h
      · simp only [hdig] at h ⊢
        exact validateCharsWithPct_mono (fun c hc => by simp_all) p.1.toList h
  | cons c rest =>
    by_cases hbr : c = '['
    · subst hbr
      simpa [hlist] using h
    · simp only [hlist] at h ⊢
      have hne : ∀ {α : Type} (a : List Char → α) (b : α),
          (match c :: rest with | '[' :: r => a r | _ => b) = b := by
        intro α a b
        split
        · rename_i heq
          exact absurd (List.cons.inj heq).1 hbr
        · rfl
      rw [hne] at h ⊢
      cases hsp : splitOnce hp ':' with
      | none =>
        simp only [hsp] at h ⊢
        exact validateCharsWithPct_mono (fun ch hc => by simp_all) (c :: rest) h
      | some p =>
        simp only [hsp] at h ⊢
        by_cases hdig : (!p.2.toList.all isAsciiDigit) = true
        · simp [hdig] at h
        · simp only [hdig] at h ⊢
          exact validateCharsWithPct_mono (fun ch hc => by simp_all) p.1.toList h

private theorem validateAuthority_mono {auth : String}
    (h : validateAuthority false auth = .ok ()) :
    validateAuthority true auth = .ok () := by
  unfold validateAuthority at h ⊢
  cases hsp : splitOnce auth '@' with
  | none =>
    simp only [hsp] at h ⊢
    exact validateAuthority_hostport_mono auth h
  | some p =>
    rcases p with ⟨ui, hp⟩
    rw [hsp] at h
    dsimp only [Bind.bind, Except.bind] at h ⊢
    cases hui : validateCharsWithPct (fun c => isUserinfoChar c || (false && isUcsChar c)) ui.toList with
    | error e =>
      rw [hui] at h
      cases h
    | ok _ =>
      have hui' := validateCharsWithPct_mono
        (q := fun c => isUserinfoChar c || (true && isUcsChar c))
        (fun c hc => by simp_all) ui.toList hui
      rw [hui] at h
      rw [hui']
      dsimp only at h ⊢
      exact validateAuthority_hostport_mono hp h

private theorem validatePath_mono {hasScheme hasAuth : Bool} {path : String}
    (h : validatePath false hasScheme hasAuth path = .ok ()) :
    validatePath true hasScheme hasAuth path = .ok () := by
  have hOrMono : ∀ c,
      (c == '/' || (isPcharNoPct c || (false && isUcsChar c))) = true →
      (c == '/' || (isPcharNoPct c || (true && isUcsChar c))) = true := by
    intro c hc
    simp only [Bool.or_eq_true, Bool.false_and, Bool.or_false, Bool.true_and] at hc ⊢
    rcases hc with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  unfold validatePath at h ⊢
  by_cases ha : hasAuth = true
  · simp only [ha, ↓reduceIte] at h ⊢
    by_cases he : path.isEmpty = true
    · simp [he]
    · simp only [he] at h ⊢
      by_cases hp : hasPrefix path "/" = true
      · simp only [hp, ↓reduceIte] at h ⊢
        exact validateCharsWithPct_mono hOrMono path.toList h
      · simp [hp] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hs : hasScheme = true
    · simp only [hs, ↓reduceIte] at h ⊢
      by_cases he : path.isEmpty = true
      · simp [he]
      · simp only [he] at h ⊢
        by_cases h2 : hasPrefix path "//" = true
        · simp [h2] at h
        · simp only [h2] at h ⊢
          exact validateCharsWithPct_mono hOrMono path.toList h
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases he : path.isEmpty = true
      · simp [he]
      · simp only [he] at h ⊢
        by_cases h2 : hasPrefix path "//" = true
        · simp [h2] at h
        · simp only [h2] at h ⊢
          by_cases h1 : hasPrefix path "/" = true
          · simp only [h1, ↓reduceIte] at h ⊢
            exact validateCharsWithPct_mono hOrMono path.toList h
          · simp only [h1] at h ⊢
            cases hsp : splitOnce path '/' with
            | none =>
              simp only [hsp] at h ⊢
              exact validateCharsWithPct_mono (fun c hc => by simp_all) path.toList h
            | some p =>
              rw [hsp] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              dsimp only [Bind.bind, Except.bind] at h ⊢
              cases hfirst :
                  validateCharsWithPct
                    (fun c => (isPcharNoPct c || (false && isUcsChar c)) && c != ':') p.1.toList with
              | error e =>
                rw [hfirst] at h
                cases h
              | ok _ =>
                have hfirst' :=
                  validateCharsWithPct_mono
                    (q := fun c => (isPcharNoPct c || (true && isUcsChar c)) && c != ':')
                    (fun c hc => by simp_all) p.1.toList hfirst
                rw [hfirst] at h
                rw [hfirst']
                dsimp only at h ⊢
                exact validateCharsWithPct_mono hOrMono p.2.toList h

private theorem validateReference_tail_mono (hasScheme hasAuth : Bool) (path : String)
    (query fragment : Option String) :
    (do
      validatePath false hasScheme hasAuth path
      match query with
      | some q =>
        validateCharsWithPct
          (fun c => isQueryOrFragChar c || (false && (isUcsChar c || isIPrivate c))) q.toList
      | none => pure ()
      match fragment with
      | some f =>
        validateCharsWithPct (fun c => isQueryOrFragChar c || (false && isUcsChar c)) f.toList
      | none => pure ()) = Except.ok () →
    (do
      validatePath true hasScheme hasAuth path
      match query with
      | some q =>
        validateCharsWithPct
          (fun c => isQueryOrFragChar c || (true && (isUcsChar c || isIPrivate c))) q.toList
      | none => pure ()
      match fragment with
      | some f =>
        validateCharsWithPct (fun c => isQueryOrFragChar c || (true && isUcsChar c)) f.toList
      | none => pure ()) = Except.ok () := by
  intro h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  cases hp : validatePath false hasScheme hasAuth path with
  | error e => simp [hp] at h
  | ok _ =>
    have hp' := validatePath_mono hp
    rw [hp] at h
    rw [hp']
    dsimp only at h ⊢
    cases query with
    | none =>
      cases fragment with
      | none => exact h
      | some f => exact validateCharsWithPct_mono (fun c hc => by simp_all) f.toList h
    | some q =>
      dsimp only at h ⊢
      cases hq : validateCharsWithPct
          (fun c => isQueryOrFragChar c || (false && (isUcsChar c || isIPrivate c))) q.toList with
      | error e =>
        rw [hq] at h
        cases h
      | ok _ =>
        have hq' := validateCharsWithPct_mono
          (q := fun c => isQueryOrFragChar c || (true && (isUcsChar c || isIPrivate c)))
          (fun c hc => by simp_all) q.toList hq
        rw [hq] at h
        rw [hq']
        dsimp only at h ⊢
        cases fragment with
        | none => exact h
        | some f => exact validateCharsWithPct_mono (fun c hc => by simp_all) f.toList h

private theorem validateReference_auth_mono (hasScheme : Bool) (authority : Option String)
    (path : String) (query fragment : Option String) :
    (do
      match authority with
      | some auth => validateAuthority false auth
      | none => pure ()
      validatePath false hasScheme authority.isSome path
      match query with
      | some q =>
        validateCharsWithPct
          (fun c => isQueryOrFragChar c || (false && (isUcsChar c || isIPrivate c))) q.toList
      | none => pure ()
      match fragment with
      | some f =>
        validateCharsWithPct (fun c => isQueryOrFragChar c || (false && isUcsChar c)) f.toList
      | none => pure ()) = Except.ok () →
    (do
      match authority with
      | some auth => validateAuthority true auth
      | none => pure ()
      validatePath true hasScheme authority.isSome path
      match query with
      | some q =>
        validateCharsWithPct
          (fun c => isQueryOrFragChar c || (true && (isUcsChar c || isIPrivate c))) q.toList
      | none => pure ()
      match fragment with
      | some f =>
        validateCharsWithPct (fun c => isQueryOrFragChar c || (true && isUcsChar c)) f.toList
      | none => pure ()) = Except.ok () := by
  intro h
  cases authority with
  | none =>
    exact validateReference_tail_mono hasScheme false path query fragment h
  | some auth =>
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
    cases ha : validateAuthority false auth with
    | error e => simp [ha] at h
    | ok _ =>
      have ha' := validateAuthority_mono ha
      simp only [ha, ha'] at h ⊢
      exact validateReference_tail_mono hasScheme true path query fragment h

private theorem validateReference_mono {u : Reference}
    (h : validateReference false u = .ok ()) :
    validateReference true u = .ok () := by
  rcases u with ⟨scheme, authority, path, query, fragment⟩
  unfold validateReference at h ⊢
  cases scheme with
  | none =>
    exact validateReference_auth_mono false authority path query fragment h
  | some sc =>
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
    cases hlist : sc.toList with
    | nil => simp [hlist] at h
    | cons c cs =>
      simp only [hlist] at h ⊢
      by_cases hbad : (!(isSchemeFirst c && cs.all isSchemeChar)) = true
      · simp [hbad] at h
      · simp only [hbad] at h ⊢
        exact validateReference_auth_mono true authority path query fragment h

/-- Every strictly valid RFC 3986 URI-reference is also a valid RFC 3987 IRI-reference. -/
theorem parseStrict_implies_parseIriReference {s : String} {u : Reference}
    (h : parseStrict s = .ok u) : parseIriReference s = .ok u := by
  unfold parseStrict at h
  unfold parseIriReference
  cases hv : validateReference false (parse s) with
  | error e => simp [hv, Bind.bind, Except.bind] at h
  | ok _ =>
    have hv' := validateReference_mono hv
    simp only [hv, hv', Bind.bind, Except.bind] at h ⊢
    exact h

/-- Every strictly valid RFC 3986 URI is also a valid RFC 3987 IRI. -/
theorem parseAbsolute_implies_parseIri {s : String} {u : Reference}
    (h : parseAbsolute s = .ok u) : parseIri s = .ok u := by
  unfold parseAbsolute at h
  unfold parseIri
  cases hp : parseStrict s with
  | error e => simp [hp, Bind.bind, Except.bind] at h
  | ok u0 =>
    have hp' := parseStrict_implies_parseIriReference hp
    simp only [hp, hp', Bind.bind, Except.bind] at h ⊢
    exact h

/-- Boolean counterpart: every valid RFC 3986 URI-reference is a valid RFC 3987 IRI-reference. -/
theorem isValidReference_implies_isValidIriReference {s : String}
    (h : isValidReference s = true) : isValidIriReference s = true := by
  unfold isValidReference at h
  cases hp : parseStrict s with
  | error e => simp [hp] at h
  | ok u =>
    have hp' := parseStrict_implies_parseIriReference hp
    simp [isValidIriReference, hp']

/-- Boolean counterpart: every valid RFC 3986 URI is a valid RFC 3987 IRI. -/
theorem isValidUri_implies_isValidIri {s : String}
    (h : isValidUri s = true) : isValidIri s = true := by
  unfold isValidUri at h
  cases hp : parseAbsolute s with
  | error e => simp [hp] at h
  | ok u =>
    have hp' := parseAbsolute_implies_parseIri hp
    simp [isValidIri, hp']

/-!
## Idempotence of {lit}`removeDotSegments`
-/

private def ValidSlashSeg (seg : List Char) : Prop :=
  ∃ body, seg = '/' :: body ∧ '/' ∉ body ∧ body ≠ ['.'] ∧ body ≠ ['.', '.']

private def ValidFirstSeg (seg : List Char) : Prop :=
  ValidSlashSeg seg ∨
    (∃ c body, seg = c :: body ∧ c ≠ '/' ∧ '/' ∉ body ∧
      c :: body ≠ ['.'] ∧ c :: body ≠ ['.', '.'])

private def ValidSegList : List (List Char) → Prop
  | [] => True
  | seg :: rest => ValidFirstSeg seg ∧ ∀ s ∈ rest, ValidSlashSeg s

private theorem validSegList_append_slash {l : List (List Char)} {seg : List Char}
    (hl : ValidSegList l) (hs : ValidSlashSeg seg) :
    ValidSegList (l ++ [seg]) := by
  cases l with
  | nil =>
    exact ⟨Or.inl hs, by intro _ hm; cases hm⟩
  | cons hd tl =>
    change ValidFirstSeg hd ∧ ∀ s ∈ tl ++ [seg], ValidSlashSeg s
    refine ⟨hl.1, ?_⟩
    intro s hm
    rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with htl | rfl
    · exact hl.2 s htl
    · exact hs

private theorem validSegList_prefix {l : List (List Char)} {x : List Char}
    (h : ValidSegList (l ++ [x])) : ValidSegList l := by
  cases l with
  | nil => trivial
  | cons hd tl =>
    refine ⟨h.1, ?_⟩
    intro s hm
    exact h.2 s (List.mem_append_left _ hm)

private theorem takeUntilSlash_spec (acc inp : List Char) (hacc : '/' ∉ acc) :
    let (seg, rem) := takeUntilSlash acc inp
    acc.reverse ++ inp = seg ++ rem ∧
    '/' ∉ seg ∧
    (rem = [] ∨ ∃ r, rem = '/' :: r) := by
  fun_induction takeUntilSlash acc inp with
  | case1 acc =>
    exact ⟨by simp, by simpa using hacc, Or.inl rfl⟩
  | case2 acc rest =>
    exact ⟨by simp, by simpa using hacc, Or.inr ⟨rest, rfl⟩⟩
  | case3 acc c rest hne ih =>
    have hacc' : '/' ∉ c :: acc := by
      intro hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hne rfl
      · exact hacc hm
    have hres := ih hacc'
    simpa [List.reverse_cons, List.append_assoc] using hres

private theorem takeUntilSlash_append_slash_or_nil (acc body rem : List Char)
    (hbody : '/' ∉ body) (hrem : rem = [] ∨ ∃ r, rem = '/' :: r) :
    takeUntilSlash acc (body ++ rem) = (acc.reverse ++ body, rem) := by
  induction body generalizing acc with
  | nil =>
    rcases hrem with rfl | ⟨r, rfl⟩
    · simp [takeUntilSlash]
    · simp [takeUntilSlash]
  | cons c tl ih =>
    have hc : c ≠ '/' := fun h => hbody (h ▸ List.mem_cons_self)
    have htl : '/' ∉ tl := fun hm => hbody (List.mem_cons_of_mem _ hm)
    have hstep : takeUntilSlash acc (c :: (tl ++ rem)) =
        takeUntilSlash (c :: acc) (tl ++ rem) := by
      conv => lhs; unfold takeUntilSlash
      split
      · contradiction
      · rename_i heq; exact absurd (List.cons.inj heq).1 hc
      · rename_i heq; rcases List.cons.inj heq with ⟨rfl, rfl⟩; rfl
    simp only [List.cons_append]
    rw [hstep, ih (c :: acc) htl]
    simp [List.reverse_cons, List.append_assoc]

private theorem removeDotSegments_step_valid (fuel : Nat) (inp : List Char)
    (out : List (List Char))
    (hvalid : ValidSegList out.reverse)
    (hslash : out ≠ [] → inp = [] ∨ ∃ r, inp = '/' :: r) :
    ∃ segs, ValidSegList segs ∧ removeDotSegments.step fuel inp out = String.ofList segs.flatten := by
  fun_induction removeDotSegments.step fuel inp out with
  | case1 inp out =>
    exact ⟨out.reverse, hvalid, rfl⟩
  | case2 out fuel' =>
    exact ⟨out.reverse, hvalid, rfl⟩
  | case3 out fuel' rest ih =>
    cases out with
    | nil => exact ih trivial (by intro h; exact absurd rfl h)
    | cons _ _ => rcases hslash (by simp) with h | ⟨_, h⟩ <;> cases h
  | case4 out fuel' rest ih =>
    cases out with
    | nil => exact ih trivial (by intro h; exact absurd rfl h)
    | cons _ _ => rcases hslash (by simp) with h | ⟨_, h⟩ <;> cases h
  | case5 out fuel' rest ih =>
    exact ih hvalid (by intro _; exact Or.inr ⟨rest, rfl⟩)
  | case6 out fuel' ih =>
    exact ih hvalid (by intro _; exact Or.inr ⟨[], rfl⟩)
  | case7 out fuel' rest out' ih =>
    have hvalid' : ValidSegList out'.reverse := by
      dsimp only [out']
      cases out with
      | nil => trivial
      | cons hd tl =>
        rw [List.reverse_cons] at hvalid
        exact validSegList_prefix hvalid
    exact ih hvalid' (by intro _; exact Or.inr ⟨rest, rfl⟩)
  | case8 out fuel' out' ih =>
    have hvalid' : ValidSegList out'.reverse := by
      dsimp only [out']
      cases out with
      | nil => trivial
      | cons hd tl =>
        rw [List.reverse_cons] at hvalid
        exact validSegList_prefix hvalid
    exact ih hvalid' (by intro _; exact Or.inr ⟨[], rfl⟩)
  | case9 out fuel' ih =>
    cases out with
    | nil => exact ih trivial (by intro h; exact absurd rfl h)
    | cons _ _ => rcases hslash (by simp) with h | ⟨_, h⟩ <;> cases h
  | case10 out fuel' ih =>
    cases out with
    | nil => exact ih trivial (by intro h; exact absurd rfl h)
    | cons _ _ => rcases hslash (by simp) with h | ⟨_, h⟩ <;> cases h
  | case11 out fuel' rest hno1 hno2 hno3 hno4 segBody rem htu ih =>
    have hspec := takeUntilSlash_spec [] rest (by simp)
    rw [htu] at hspec
    rcases hspec with ⟨hrec, hnoSlash, hrem⟩
    simp only [List.reverse_nil, List.nil_append] at hrec
    have hne1 : segBody ≠ ['.'] := by
      intro heq
      rw [heq] at hrec
      rcases hrem with rfl | ⟨r, rfl⟩
      · exact hno2 (by simp [hrec])
      · exact hno1 r (by simp [hrec])
    have hne2 : segBody ≠ ['.', '.'] := by
      intro heq
      rw [heq] at hrec
      rcases hrem with rfl | ⟨r, rfl⟩
      · exact hno4 (by simp [hrec])
      · exact hno3 r (by simp [hrec])
    have hseg : ValidSlashSeg ('/' :: segBody) := ⟨segBody, rfl, hnoSlash, hne1, hne2⟩
    have hvalid' : ValidSegList (('/' :: segBody) :: out).reverse := by
      rw [List.reverse_cons]
      exact validSegList_append_slash hvalid hseg
    exact ih hvalid' (by intro _; exact hrem)
  | case12 out fuel' c rest hno1 hno2 hno3 hno4 hno5 hno6 hno7 hno8 hno9 segBody rem htu ih =>
    have hc : c ≠ '/' := hno9
    have hout : out = [] := by
      cases out with
      | nil => rfl
      | cons _ _ =>
        rcases hslash (by simp) with h | ⟨_, h⟩
        · cases h
        · exact absurd (List.cons.inj h).1 hc
    subst hout
    have hspec := takeUntilSlash_spec [c] rest (by simp [hc.symm])
    rw [htu] at hspec
    rcases hspec with ⟨hrec, hnoSlash, hrem⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hrec
    have hne1 : segBody ≠ ['.'] := by
      intro heq
      rw [heq] at hrec
      rcases hrem with rfl | ⟨r, rfl⟩
      · rcases List.cons.inj hrec with ⟨rfl, rfl⟩
        exact hno7 rfl rfl
      · rcases List.cons.inj hrec with ⟨rfl, rfl⟩
        exact hno2 r rfl rfl
    have hne2 : segBody ≠ ['.', '.'] := by
      intro heq
      rw [heq] at hrec
      rcases hrem with rfl | ⟨r, rfl⟩
      · rcases List.cons.inj hrec with ⟨rfl, rfl⟩
        exact hno8 rfl rfl
      · rcases List.cons.inj hrec with ⟨rfl, rfl⟩
        exact hno1 r rfl rfl
    have hseg : ValidFirstSeg segBody := by
      cases hsb : segBody with
      | nil =>
        rw [hsb, List.nil_append] at hrec
        rcases hrem with rfl | ⟨r, rfl⟩
        · cases hrec
        · exact absurd (List.cons.inj hrec).1 hc
      | cons c0 body =>
        rw [hsb] at hnoSlash hne1 hne2
        have hc0 : c0 = c := by
          rw [hsb, List.cons_append] at hrec
          exact (List.cons.inj hrec).1.symm
        subst hc0
        exact Or.inr ⟨c0, body, rfl, hc,
          fun hm => hnoSlash (List.mem_cons_of_mem _ hm), hne1, hne2⟩
    have hvalid' : ValidSegList [segBody] := ⟨hseg, by intro _ hm; cases hm⟩
    exact ih hvalid' (by intro _; exact hrem)

private theorem slashSegs_flatten_nil_or_slash {segs : List (List Char)}
    (hsegs : ∀ s ∈ segs, ValidSlashSeg s) :
    segs.flatten = [] ∨ ∃ r, segs.flatten = '/' :: r := by
  cases segs with
  | nil => exact Or.inl rfl
  | cons seg rest =>
    rcases hsegs seg List.mem_cons_self with ⟨body, rfl, _, _, _⟩
    exact Or.inr ⟨body ++ rest.flatten, rfl⟩

private theorem body_append_ne_dot_cases {body rem : List Char}
    (hnoSlash : '/' ∉ body) (hne1 : body ≠ ['.']) (hne2 : body ≠ ['.', '.'])
    (hrem : rem = [] ∨ ∃ r, rem = '/' :: r) :
    (∀ r, body ++ rem ≠ '.' :: '/' :: r) ∧
    (body ++ rem ≠ ['.']) ∧
    (∀ r, body ++ rem ≠ '.' :: '.' :: '/' :: r) ∧
    (body ++ rem ≠ ['.', '.']) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r heq
    cases body with
    | nil =>
      rcases hrem with rfl | ⟨t, rfl⟩ <;> cases heq
    | cons a ta =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      cases ta with
      | nil => exact hne1 rfl
      | cons b tb =>
        simp only [List.cons_append, List.cons.injEq] at htail
        rcases htail with ⟨rfl, _⟩
        exact hnoSlash (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro heq
    cases body with
    | nil =>
      rcases hrem with rfl | ⟨t, rfl⟩ <;> cases heq
    | cons a ta =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      cases ta with
      | nil => exact hne1 rfl
      | cons b tb => simp at htail
  · intro r heq
    cases body with
    | nil =>
      rcases hrem with rfl | ⟨t, rfl⟩ <;> cases heq
    | cons a ta =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      cases ta with
      | nil =>
        rcases hrem with rfl | ⟨t, rfl⟩ <;> cases htail
      | cons b tb =>
        simp only [List.cons_append, List.cons.injEq] at htail
        rcases htail with ⟨rfl, htail2⟩
        cases tb with
        | nil => exact hne2 rfl
        | cons c tc =>
          simp only [List.cons_append, List.cons.injEq] at htail2
          rcases htail2 with ⟨rfl, _⟩
          exact hnoSlash (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro heq
    cases body with
    | nil =>
      rcases hrem with rfl | ⟨t, rfl⟩ <;> cases heq
    | cons a ta =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      cases ta with
      | nil =>
        rcases hrem with rfl | ⟨t, rfl⟩ <;> cases htail
      | cons b tb =>
        simp only [List.cons_append, List.cons.injEq] at htail
        rcases htail with ⟨rfl, htail2⟩
        cases tb with
        | nil => exact hne2 rfl
        | cons c tc => simp at htail2

private theorem removeDotSegments_step_slash_branch (fuel' : Nat)
    (body rem : List Char) (out : List (List Char))
    (hnoSlash : '/' ∉ body) (hne1 : body ≠ ['.']) (hne2 : body ≠ ['.', '.'])
    (hrem : rem = [] ∨ ∃ r, rem = '/' :: r) :
    removeDotSegments.step (fuel' + 1) ('/' :: (body ++ rem)) out =
      removeDotSegments.step fuel' rem (('/' :: body) :: out) := by
  have ⟨h1, h2, h3, h4⟩ := body_append_ne_dot_cases hnoSlash hne1 hne2 hrem
  have htu : takeUntilSlash [] (body ++ rem) = (body, rem) := by
    simpa using takeUntilSlash_append_slash_or_nil [] body rem hnoSlash hrem
  conv => lhs; unfold removeDotSegments.step
  dsimp only
  split
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i r heq; exact absurd (List.cons.inj heq).2 (h1 r)
  · rename_i heq; exact absurd (List.cons.inj heq).2 h2
  · rename_i r heq; exact absurd (List.cons.inj heq).2 (h3 r)
  · rename_i heq; exact absurd (List.cons.inj heq).2 h4
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq
    have hrest := (List.cons.inj heq).2
    rw [← hrest, htu]
  · rename_i hno9 heq
    exact absurd (List.cons.inj heq).1.symm hno9

private theorem removeDotSegments_step_first_branch (fuel' : Nat)
    (c : Char) (body rem : List Char) (out : List (List Char))
    (hc : c ≠ '/') (hnoSlash : '/' ∉ body)
    (hne1 : c :: body ≠ ['.']) (hne2 : c :: body ≠ ['.', '.'])
    (hrem : rem = [] ∨ ∃ r, rem = '/' :: r) :
    removeDotSegments.step (fuel' + 1) (c :: (body ++ rem)) out =
      removeDotSegments.step fuel' rem ((c :: body) :: out) := by
  have hnoSlashFull : '/' ∉ c :: body := by
    intro hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hc rfl
    · exact hnoSlash hm
  have ⟨h1, h2, h3, h4⟩ := body_append_ne_dot_cases hnoSlashFull hne1 hne2 hrem
  have htu : takeUntilSlash [c] (body ++ rem) = (c :: body, rem) := by
    simpa using takeUntilSlash_append_slash_or_nil [c] body rem hnoSlash hrem
  conv => lhs; unfold removeDotSegments.step
  dsimp only
  split
  · contradiction
  · rename_i r heq; exact absurd heq (h3 r)
  · rename_i r heq; exact absurd heq (h1 r)
  · rename_i r heq; exact absurd (List.cons.inj heq).1 hc
  · rename_i heq; exact absurd (List.cons.inj heq).1 hc
  · rename_i r heq; exact absurd (List.cons.inj heq).1 hc
  · rename_i heq; exact absurd (List.cons.inj heq).1 hc
  · rename_i heq; exact absurd heq h2
  · rename_i heq; exact absurd heq h4
  · rename_i r heq; exact absurd (List.cons.inj heq).1 hc
  · rename_i c0 rest _ _ _ _ _ _ _ _ _ _ heq
    rcases List.cons.inj heq with ⟨rfl, rfl⟩
    rw [htu]

private theorem removeDotSegments_step_slash_segs (segs : List (List Char))
    (hsegs : ∀ s ∈ segs, ValidSlashSeg s)
    (out : List (List Char)) (fuel : Nat) (hfuel : segs.flatten.length + 1 ≤ fuel) :
    removeDotSegments.step fuel segs.flatten out =
      String.ofList (out.reverse ++ segs).flatten := by
  induction segs generalizing out fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp [removeDotSegments.step]
  | cons seg rest ih =>
    rcases hsegs seg List.mem_cons_self with ⟨body, rfl, hnoSlash, hne1, hne2⟩
    have hrestValid : ∀ s ∈ rest, ValidSlashSeg s := fun s hm =>
      hsegs s (List.mem_cons_of_mem _ hm)
    have hrem := slashSegs_flatten_nil_or_slash hrestValid
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hfuel' : rest.flatten.length + 1 ≤ fuel' := by
        simp only [List.flatten_cons, List.length_append, List.length_cons] at hfuel
        omega
      simp only [List.flatten_cons, List.cons_append]
      rw [removeDotSegments_step_slash_branch fuel' body rest.flatten out hnoSlash hne1 hne2 hrem]
      rw [ih hrestValid (('/' :: body) :: out) fuel' hfuel']
      simp [List.reverse_cons, List.append_assoc]

private theorem removeDotSegments_of_validSegList (segs : List (List Char))
    (hvalid : ValidSegList segs) :
    removeDotSegments (String.ofList segs.flatten) = String.ofList segs.flatten := by
  unfold removeDotSegments
  rw [String.toList_ofList]
  cases segs with
  | nil => rfl
  | cons seg rest =>
    rcases hvalid with ⟨hfirst, hrest⟩
    rcases hfirst with hslash | ⟨c, body, rfl, hc, hnoSlash, hne1, hne2⟩
    · have hall : ∀ s ∈ seg :: rest, ValidSlashSeg s := by
        intro s hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact hslash
        · exact hrest s hm
      have h := removeDotSegments_step_slash_segs (seg :: rest) hall []
        ((seg :: rest).flatten.length + 4) (by omega)
      simpa using h
    · have hrem := slashSegs_flatten_nil_or_slash hrest
      have hfuel' : rest.flatten.length + 1 ≤ (c :: (body ++ rest.flatten)).length + 3 := by
        simp only [List.length_cons, List.length_append]
        omega
      simp only [List.flatten_cons, List.cons_append]
      rw [show (c :: (body ++ rest.flatten)).length + 4 =
            ((c :: (body ++ rest.flatten)).length + 3) + 1 from rfl]
      rw [removeDotSegments_step_first_branch ((c :: (body ++ rest.flatten)).length + 3)
        c body rest.flatten [] hc hnoSlash hne1 hne2 hrem]
      have h := removeDotSegments_step_slash_segs rest hrest [c :: body]
        ((c :: (body ++ rest.flatten)).length + 3) hfuel'
      simpa using h

/-- RFC 3986 §5.2.4 {name}`removeDotSegments` is unconditionally idempotent on all strings. -/
theorem removeDotSegments_idempotent (s : String) :
    removeDotSegments (removeDotSegments s) = removeDotSegments s := by
  have ⟨segs, hvalid, heq⟩ :=
    removeDotSegments_step_valid (s.toList.length + 4) s.toList [] trivial
      (by intro h; exact absurd rfl h)
  have h1 : removeDotSegments s = String.ofList segs.flatten := heq
  rw [h1]
  exact removeDotSegments_of_validSegList segs hvalid

/-!
## Idempotence of Percent, Authority, and Reference Normalization
-/

private theorem normalizePercentCharsGo_append (lh : Bool) (acc1 acc2 cs : List Char) :
    normalizePercentCharsGo lh (acc1 ++ acc2) cs =
      acc2.reverse ++ normalizePercentCharsGo lh acc1 cs := by
  fun_induction normalizePercentCharsGo lh acc1 cs with
  | case1 acc1 =>
    simp [normalizePercentCharsGo]
  | case2 acc1 h1 h2 rest v1 v2 hv2 hv1 b hunres c c' ih =>
    have hb : isUnreservedByte (v1 * 16 + v2) = true := hunres
    conv => lhs; simp only [normalizePercentCharsGo, hv1, hv2, hb, ↓reduceIte]
    exact ih
  | case3 acc1 h1 h2 rest v1 v2 hv2 hv1 b hunres ih =>
    have hb : isUnreservedByte (v1 * 16 + v2) = false := Bool.eq_false_iff.mpr hunres
    conv => lhs; simp only [normalizePercentCharsGo, hv1, hv2, hb, Bool.false_eq_true, ↓reduceIte]
    exact ih
  | case4 acc1 h1 h2 rest hnone ih =>
    cases h1v : hexDigitVal h1 with
    | none =>
      conv => lhs; simp only [normalizePercentCharsGo, h1v]
      exact ih
    | some v1 =>
      cases h2v : hexDigitVal h2 with
      | none =>
        conv => lhs; simp only [normalizePercentCharsGo, h1v, h2v]
        exact ih
      | some v2 => exact absurd h2v (hnone v1 v2 h1v)
  | case5 acc1 c rest hnotpct c' ih =>
    conv => lhs; unfold normalizePercentCharsGo
    split
    · contradiction
    · rename_i h1 h2 r heq
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact absurd rfl (hnotpct h1 h2 r rfl)
    · rename_i c0 r _ heq
      rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact ih

private theorem normalizePercentCharsGo_eq (lh : Bool) (acc cs : List Char) :
    normalizePercentCharsGo lh acc cs = acc.reverse ++ normalizePercentChars lh cs := by
  simpa [normalizePercentChars] using normalizePercentCharsGo_append lh [] acc cs

private theorem normalizePercentChars_cons_ne_pct (lh : Bool) (c : Char) (rest : List Char)
    (hc : c ≠ '%') :
    normalizePercentChars lh (c :: rest) =
      (if lh then toAsciiLowerChar c else c) :: normalizePercentChars lh rest := by
  unfold normalizePercentChars
  conv => lhs; unfold normalizePercentCharsGo
  split
  · contradiction
  · rename_i h1 h2 r heq
    exact absurd (List.cons.inj heq).1 hc
  · rename_i c0 r _ heq
    rcases List.cons.inj heq with ⟨rfl, rfl⟩
    rw [normalizePercentCharsGo_eq]
    rfl

private theorem normalizePercentChars_pct (lh : Bool) (h1 h2 : Char) (rest : List Char)
    {v1 v2 : UInt8} (hv1 : hexDigitVal h1 = some v1) (hv2 : hexDigitVal h2 = some v2) :
    normalizePercentChars lh ('%' :: h1 :: h2 :: rest) =
      let b : UInt8 := v1 * 16 + v2
      if isUnreservedByte b then
        let c := Char.ofNat b.toNat
        (if lh then toAsciiLowerChar c else c) :: normalizePercentChars lh rest
      else
        '%' :: hexCharUpper v1.toNat :: hexCharUpper v2.toNat :: normalizePercentChars lh rest := by
  unfold normalizePercentChars
  conv => lhs; simp only [normalizePercentCharsGo]
  rw [hv1, hv2]
  dsimp only
  split
  · rw [normalizePercentCharsGo_eq]; rfl
  · rw [normalizePercentCharsGo_eq]; rfl

private theorem hexDigitVal_lt_16 {c : Char} {v : UInt8} (h : hexDigitVal c = some v) :
    v.toNat < 16 := by
  unfold hexDigitVal at h
  by_cases h1 : ('0' ≤ c && c ≤ '9') = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    subst v
    have hb : 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h1
      exact h1
    change (UInt8.ofNat (c.val.toNat - 48)).toNat < 16
    rw [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
    omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : ('a' ≤ c && c ≤ 'f') = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      subst v
      have hb : 97 ≤ c.val.toNat ∧ c.val.toNat ≤ 102 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h2
        exact h2
      change (UInt8.ofNat (c.val.toNat - 97 + 10)).toNat < 16
      rw [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
      omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : ('A' ≤ c && c ≤ 'F') = true
      · simp only [h3, ↓reduceIte, Option.some.injEq] at h
        subst v
        have hb : 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 70 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h3
          exact h3
        change (UInt8.ofNat (c.val.toNat - 65 + 10)).toNat < 16
        rw [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
        omega
      · simp [h3] at h

private theorem hexDigitVal_of_isAsciiHexDigit {c : Char} (h : isAsciiHexDigit c = true) :
    ∃ v, hexDigitVal c = some v ∧ v.toNat < 16 := by
  by_cases h1 : ('0' ≤ c && c ≤ '9') = true
  · have hv : hexDigitVal c = some (UInt8.ofNat (c.toNat - '0'.toNat)) := by
      unfold hexDigitVal; simp [h1]
    exact ⟨_, hv, hexDigitVal_lt_16 hv⟩
  · by_cases h2 : ('a' ≤ c && c ≤ 'f') = true
    · have hv : hexDigitVal c = some (UInt8.ofNat (c.toNat - 'a'.toNat + 10)) := by
        unfold hexDigitVal; simp [h1, h2]
      exact ⟨_, hv, hexDigitVal_lt_16 hv⟩
    · by_cases h3 : ('A' ≤ c && c ≤ 'F') = true
      · have hv : hexDigitVal c = some (UInt8.ofNat (c.toNat - 'A'.toNat + 10)) := by
          unfold hexDigitVal; simp [h1, h2, h3]
        exact ⟨_, hv, hexDigitVal_lt_16 hv⟩
      · exfalso
        unfold isAsciiHexDigit isAsciiDigit at h
        simp [h1, h2, h3] at h

private theorem hexDigitVal_hexCharUpper_u8 {v : UInt8} (hv : v.toNat < 16) :
    hexDigitVal (hexCharUpper v.toNat) = some v := by
  have h16 : ∀ n : Fin 16, hexDigitVal (hexCharUpper n.val) = some (UInt8.ofNat n.val) := by
    decide
  have h := h16 ⟨v.toNat, hv⟩
  simpa [UInt8.ofNat_toNat] using h

private theorem hexCharUpper_ne_of_lt16 {n : Nat} (hn : n < 16) :
    hexCharUpper n ≠ '/' ∧ hexCharUpper n ≠ '.' ∧ hexCharUpper n ≠ '%' ∧
    hexCharUpper n ≠ '@' ∧ hexCharUpper n ≠ ':' ∧ hexCharUpper n ≠ ']' := by
  have h16 : ∀ k : Fin 16,
      hexCharUpper k.val ≠ '/' ∧ hexCharUpper k.val ≠ '.' ∧ hexCharUpper k.val ≠ '%' ∧
      hexCharUpper k.val ≠ '@' ∧ hexCharUpper k.val ≠ ':' ∧ hexCharUpper k.val ≠ ']' := by
    decide
  exact h16 ⟨n, hn⟩

private theorem toAsciiLowerChar_ne_of_ne_lower {c x : Char} (hc : c ≠ x)
    (hx : x.toNat < 97 ∨ x.toNat > 122) : toAsciiLowerChar c ≠ x := by
  unfold toAsciiLowerChar
  split
  · rename_i h
    have h1 : 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h
      exact h
    intro heq
    have hval := congrArg Char.toNat heq
    have hvalid : Nat.IsValidChar (c.val.toNat + 32) := Or.inl (by omega)
    have hleft : (Char.ofNat (c.toNat + 32)).toNat = c.val.toNat + 32 := by
      simp only [Char.ofNat, Char.toNat, hvalid, ↓reduceDIte, Char.ofNatAux]
      rfl
    rw [hleft] at hval
    omega
  · exact hc

private theorem unreservedByte_ne_of_not_unreserved {b : UInt8} {x : Char}
    (hb : isUnreservedByte b = true) (hxlt : x.toNat < 256)
    (hxnot : isUnreservedByte (UInt8.ofNat x.toNat) = false) :
    Char.ofNat b.toNat ≠ x := by
  intro heq
  have hval := congrArg Char.toNat heq
  have hbound : b.toNat < 256 := b.toBitVec.isLt
  have hvalid : Nat.IsValidChar b.toNat := Or.inl (by omega)
  have hleft : (Char.ofNat b.toNat).toNat = b.toNat := by
    simp only [Char.ofNat, Char.toNat, hvalid, ↓reduceDIte, Char.ofNatAux]
    rfl
  rw [hleft] at hval
  have hbeq : b = UInt8.ofNat x.toNat := by
    apply UInt8.toNat_inj.mp
    rw [hval, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hxlt).symm
  rw [hbeq, hxnot] at hb
  cases hb

private theorem unreservedByte_ne_special {b : UInt8} (hb : isUnreservedByte b = true) :
    Char.ofNat b.toNat ≠ '%' ∧ Char.ofNat b.toNat ≠ '@' ∧
    Char.ofNat b.toNat ≠ ':' ∧ Char.ofNat b.toNat ≠ '[' ∧ Char.ofNat b.toNat ≠ ']' :=
  ⟨unreservedByte_ne_of_not_unreserved hb (by decide) (by decide),
   unreservedByte_ne_of_not_unreserved hb (by decide) (by decide),
   unreservedByte_ne_of_not_unreserved hb (by decide) (by decide),
   unreservedByte_ne_of_not_unreserved hb (by decide) (by decide),
   unreservedByte_ne_of_not_unreserved hb (by decide) (by decide)⟩

private inductive IsPctNormalized (lh : Bool) : List Char → Prop where
  | nil : IsPctNormalized lh []
  | pct (v1 v2 : UInt8) (rest : List Char)
      (hv1 : v1.toNat < 16) (hv2 : v2.toNat < 16)
      (hres : isUnreservedByte (v1 * 16 + v2) = false)
      (hrest : IsPctNormalized lh rest) :
      IsPctNormalized lh ('%' :: hexCharUpper v1.toNat :: hexCharUpper v2.toNat :: rest)
  | char (c : Char) (rest : List Char)
      (hne : c ≠ '%')
      (hlow : lh = true → toAsciiLowerChar c = c)
      (hrest : IsPctNormalized lh rest) :
      IsPctNormalized lh (c :: rest)

private theorem isPctNormalized_append {lh : Bool} {a b : List Char}
    (ha : IsPctNormalized lh a) (hb : IsPctNormalized lh b) :
    IsPctNormalized lh (a ++ b) := by
  induction ha with
  | nil => exact hb
  | pct v1 v2 rest hv1 hv2 hres _ ih =>
    exact IsPctNormalized.pct v1 v2 (rest ++ b) hv1 hv2 hres ih
  | char c rest hne hlow _ ih =>
    exact IsPctNormalized.char c (rest ++ b) hne hlow ih

private theorem normalizePercentChars_of_isPctNormalized {lh : Bool} {cs : List Char}
    (h : IsPctNormalized lh cs) : normalizePercentChars lh cs = cs := by
  induction h with
  | nil => rfl
  | pct v1 v2 rest hv1 hv2 hres _ ih =>
    rw [normalizePercentChars_pct lh _ _ rest (hexDigitVal_hexCharUpper_u8 hv1)
      (hexDigitVal_hexCharUpper_u8 hv2)]
    simp only [hres, Bool.false_eq_true, ↓reduceIte, ih]
  | char c rest hne hlow _ ih =>
    rw [normalizePercentChars_cons_ne_pct lh c rest hne, ih]
    cases lh
    · rfl
    · simp [hlow rfl]

private theorem isPctNormalized_normalizePercentChars_of_validate {lh : Bool} {cs : List Char}
    (h : validatePctEncoded.go cs = .ok ()) :
    IsPctNormalized lh (normalizePercentChars lh cs) := by
  fun_induction validatePctEncoded.go cs with
  | case1 =>
    exact IsPctNormalized.nil
  | case2 h1 h2 rest hhex ih =>
    simp only [Bool.and_eq_true] at hhex
    rcases hexDigitVal_of_isAsciiHexDigit hhex.1 with ⟨v1, hv1, hlt1⟩
    rcases hexDigitVal_of_isAsciiHexDigit hhex.2 with ⟨v2, hv2, hlt2⟩
    have hrest := ih h
    rw [normalizePercentChars_pct lh h1 h2 rest hv1 hv2]
    dsimp only
    by_cases hun : isUnreservedByte (v1 * 16 + v2) = true
    · simp only [hun, ↓reduceIte]
      have hne : Char.ofNat (v1 * 16 + v2).toNat ≠ '%' := (unreservedByte_ne_special hun).1
      cases lh
      · exact IsPctNormalized.char _ _ hne (by intro hn; cases hn) hrest
      · exact IsPctNormalized.char _ _
          (toAsciiLowerChar_ne_of_ne_lower hne (Or.inl (by decide)))
          (fun _ => toAsciiLowerChar_idempotent _) hrest
    · have hunf : isUnreservedByte (v1 * 16 + v2) = false := Bool.eq_false_iff.mpr hun
      simp only [hunf, Bool.false_eq_true, ↓reduceIte]
      exact IsPctNormalized.pct v1 v2 _ hlt1 hlt2 hunf hrest
  | case3 _ _ _ _ => simp at h
  | case4 _ _ => simp at h
  | case5 c rest _ hno2 ih =>
    have hcn : c ≠ '%' := hno2
    have hrest := ih h
    rw [normalizePercentChars_cons_ne_pct lh c rest hcn]
    cases lh
    · exact IsPctNormalized.char c _ hcn (by intro hn; cases hn) hrest
    · exact IsPctNormalized.char (toAsciiLowerChar c) _
        (toAsciiLowerChar_ne_of_ne_lower hcn (Or.inl (by decide)))
        (fun _ => toAsciiLowerChar_idempotent c) hrest

private theorem validatePctEncoded_of_validateCharsWithPct {p : Char → Bool} {cs : List Char}
    (h : validateCharsWithPct p cs = .ok ()) : validatePctEncoded.go cs = .ok () := by
  fun_induction validateCharsWithPct p cs with
  | case1 => rfl
  | case2 h1 h2 rest hhex ih =>
    simp only [validatePctEncoded.go, hhex, ↓reduceIte]
    exact ih h
  | case3 _ _ _ _ => simp at h
  | case4 _ _ => simp at h
  | case5 c rest _ hne _ ih =>
    have hstep : validatePctEncoded.go (c :: rest) = validatePctEncoded.go rest := by
      conv => lhs; unfold validatePctEncoded.go
      split
      · contradiction
      · rename_i heq; exact absurd (List.cons.inj heq).1 hne
      · rename_i heq; exact absurd (List.cons.inj heq).1 hne
      · rename_i heq; rcases List.cons.inj heq with ⟨rfl, rfl⟩; rfl
    rw [hstep]
    exact ih h
  | case6 _ _ _ _ _ => simp at h

/-- Percent normalization is idempotent on strings with valid RFC 3986 percent-encoding. -/
theorem normalizePercent_idempotent {s : String} (lh : Bool)
    (h : validatePctEncoded s = .ok ()) :
    normalizePercent (normalizePercent s lh) lh = normalizePercent s lh := by
  unfold normalizePercent
  rw [String.toList_ofList]
  congr 1
  exact normalizePercentChars_of_isPctNormalized
    (isPctNormalized_normalizePercentChars_of_validate h)

private theorem isPctNormalized_cons_tail {c : Char} {rest : List Char}
    (hc : c ≠ '%') (h : IsPctNormalized false (c :: rest)) : IsPctNormalized false rest := by
  cases h with
  | pct => exact absurd rfl hc
  | char _ _ _ _ hrest => exact hrest

private theorem takeUntilSlash_isPctNormalized (acc inp : List Char)
    (hacc : IsPctNormalized false acc.reverse) (hinp : IsPctNormalized false inp) :
    IsPctNormalized false (takeUntilSlash acc inp).1 ∧
    IsPctNormalized false (takeUntilSlash acc inp).2 := by
  induction hinp generalizing acc with
  | nil =>
    exact ⟨hacc, IsPctNormalized.nil⟩
  | pct v1 v2 rest hv1 hv2 hres _ ih =>
    have hne0 : '%' ≠ '/' := by decide
    have hne1 : hexCharUpper v1.toNat ≠ '/' := (hexCharUpper_ne_of_lt16 hv1).1
    have hne2 : hexCharUpper v2.toNat ≠ '/' := (hexCharUpper_ne_of_lt16 hv2).1
    have hstep1 : takeUntilSlash acc ('%' :: hexCharUpper v1.toNat :: hexCharUpper v2.toNat :: rest) =
        takeUntilSlash (hexCharUpper v2.toNat :: hexCharUpper v1.toNat :: '%' :: acc) rest := by
      have s1 : ∀ a (x : Char) r, x ≠ '/' → takeUntilSlash a (x :: r) = takeUntilSlash (x :: a) r := by
        intro a x r hx
        conv => lhs; unfold takeUntilSlash
        split
        · contradiction
        · rename_i heq; exact absurd (List.cons.inj heq).1 hx
        · rename_i heq; rcases List.cons.inj heq with ⟨rfl, rfl⟩; rfl
      rw [s1 _ '%' _ hne0, s1 _ (hexCharUpper v1.toNat) _ hne1, s1 _ (hexCharUpper v2.toNat) _ hne2]
    rw [hstep1]
    apply ih
    have hrev : (hexCharUpper v2.toNat :: hexCharUpper v1.toNat :: '%' :: acc).reverse =
        acc.reverse ++ ['%', hexCharUpper v1.toNat, hexCharUpper v2.toNat] := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev]
    exact isPctNormalized_append hacc
      (IsPctNormalized.pct v1 v2 [] hv1 hv2 hres IsPctNormalized.nil)
  | char c rest hne _ hrest ih =>
    by_cases hcs : c = '/'
    · subst hcs
      simp only [takeUntilSlash]
      exact ⟨hacc, IsPctNormalized.char '/' rest hne (by intro hn; cases hn) hrest⟩
    · have hstep : takeUntilSlash acc (c :: rest) = takeUntilSlash (c :: acc) rest := by
        conv => lhs; unfold takeUntilSlash
        split
        · contradiction
        · rename_i heq; exact absurd (List.cons.inj heq).1 hcs
        · rename_i heq; rcases List.cons.inj heq with ⟨rfl, rfl⟩; rfl
      rw [hstep]
      apply ih
      rw [List.reverse_cons]
      exact isPctNormalized_append hacc
        (IsPctNormalized.char c [] hne (by intro hn; cases hn) IsPctNormalized.nil)

private theorem isPctNormalized_flatten {segs : List (List Char)}
    (h : ∀ s ∈ segs, IsPctNormalized false s) : IsPctNormalized false segs.flatten := by
  induction segs with
  | nil => exact IsPctNormalized.nil
  | cons seg rest ih =>
    exact isPctNormalized_append (h seg List.mem_cons_self)
      (ih (fun s hm => h s (List.mem_cons_of_mem _ hm)))

private theorem removeDotSegments_step_isPctNormalized (fuel : Nat) (inp : List Char)
    (out : List (List Char))
    (hinp : IsPctNormalized false inp)
    (hout : ∀ seg ∈ out, IsPctNormalized false seg) :
    IsPctNormalized false (removeDotSegments.step fuel inp out).toList := by
  fun_induction removeDotSegments.step fuel inp out with
  | case1 inp out =>
    rw [String.toList_ofList]
    exact isPctNormalized_flatten (fun s hm => hout s (List.mem_reverse.mp hm))
  | case2 out fuel' =>
    rw [String.toList_ofList]
    exact isPctNormalized_flatten (fun s hm => hout s (List.mem_reverse.mp hm))
  | case3 out fuel' rest ih =>
    exact ih
      (isPctNormalized_cons_tail (by decide)
        (isPctNormalized_cons_tail (by decide)
          (isPctNormalized_cons_tail (by decide) hinp)))
      hout
  | case4 out fuel' rest ih =>
    exact ih
      (isPctNormalized_cons_tail (by decide)
        (isPctNormalized_cons_tail (by decide) hinp))
      hout
  | case5 out fuel' rest ih =>
    exact ih
      (isPctNormalized_cons_tail (by decide)
        (isPctNormalized_cons_tail (by decide) hinp))
      hout
  | case6 out fuel' ih =>
    exact ih (IsPctNormalized.char '/' [] (by decide) (by intro hn; cases hn) IsPctNormalized.nil) hout
  | case7 out fuel' rest out' ih =>
    apply ih
      (isPctNormalized_cons_tail (by decide)
        (isPctNormalized_cons_tail (by decide)
          (isPctNormalized_cons_tail (by decide) hinp)))
    dsimp only [out']
    cases out with
    | nil => intro _ hm; cases hm
    | cons _ tl => intro s hm; exact hout s (List.mem_cons_of_mem _ hm)
  | case8 out fuel' out' ih =>
    apply ih (IsPctNormalized.char '/' [] (by decide) (by intro hn; cases hn) IsPctNormalized.nil)
    dsimp only [out']
    cases out with
    | nil => intro _ hm; cases hm
    | cons _ tl => intro s hm; exact hout s (List.mem_cons_of_mem _ hm)
  | case9 out fuel' ih =>
    exact ih IsPctNormalized.nil hout
  | case10 out fuel' ih =>
    exact ih IsPctNormalized.nil hout
  | case11 out fuel' rest _ _ _ _ segBody rem htu ih =>
    have hrest := isPctNormalized_cons_tail (by decide) hinp
    have hpair := takeUntilSlash_isPctNormalized [] rest IsPctNormalized.nil hrest
    rw [htu] at hpair
    apply ih hpair.2
    intro s hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact IsPctNormalized.char '/' segBody (by decide) (by intro hn; cases hn) hpair.1
    · exact hout s hm
  | case12 out fuel' c rest _ _ _ _ _ _ _ _ hno9 segBody rem htu ih =>
    have hstep : takeUntilSlash [] (c :: rest) = takeUntilSlash [c] rest := by
      conv => lhs; unfold takeUntilSlash
      split
      · contradiction
      · rename_i heq; exact absurd (List.cons.inj heq).1 hno9
      · rename_i heq; rcases List.cons.inj heq with ⟨rfl, rfl⟩; rfl
    have hpair := takeUntilSlash_isPctNormalized [] (c :: rest) IsPctNormalized.nil hinp
    rw [hstep, htu] at hpair
    apply ih hpair.2
    intro s hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hpair.1
    · exact hout s hm

private theorem isPctNormalized_removeDotSegments {s : String}
    (h : IsPctNormalized false s.toList) :
    IsPctNormalized false (removeDotSegments s).toList := by
  unfold removeDotSegments
  exact removeDotSegments_step_isPctNormalized (s.toList.length + 4) s.toList [] h (by simp)

private theorem splitOnceGo_append_acc (sep : Char) (before tail cs : List Char) :
    splitOnceGo sep (before ++ tail) cs =
      (splitOnceGo sep before cs).map (fun p => (String.ofList tail.reverse ++ p.1, p.2)) := by
  induction cs generalizing before with
  | nil => rfl
  | cons c rest ih =>
    unfold splitOnceGo
    by_cases hc : c = sep
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq,
        and_true]
      apply string_eq_of_toList_eq
      simp [List.reverse_append]
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
      exact ih (c :: before)

private theorem splitOnceGo_append_sep {sep : Char} (before a b : List Char) (ha : sep ∉ a) :
    splitOnceGo sep before (a ++ sep :: b) =
      some (String.ofList (before.reverse ++ a), String.ofList b) := by
  induction a generalizing before with
  | nil =>
    simp [splitOnceGo]
  | cons c rest ih =>
    have hc : c ≠ sep := fun h => ha (h ▸ List.mem_cons_self)
    have hrest : sep ∉ rest := fun hm => ha (List.mem_cons_of_mem _ hm)
    simp only [List.cons_append, splitOnceGo, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
    rw [ih (c :: before) hrest]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitOnce_append_sep {sep : Char} {a b : String} (ha : sep ∉ a.toList) :
    splitOnce (a ++ String.singleton sep ++ b) sep = some (a, b) := by
  unfold splitOnce
  have hlist : (a ++ String.singleton sep ++ b).toList = a.toList ++ sep :: b.toList := by
    simp [String.toList_append]
  rw [hlist, splitOnceGo_append_sep [] a.toList b.toList ha]
  simp

private theorem normalizePercentCharsGo_not_mem (lh : Bool) (x : Char) (acc cs : List Char)
    (hx_pct : x ≠ '%')
    (hx_low : x.toNat < 97 ∨ x.toNat > 122)
    (hx_hex : ∀ n, n < 16 → hexCharUpper n ≠ x)
    (hx_unres : ∀ b : UInt8, isUnreservedByte b = true → Char.ofNat b.toNat ≠ x)
    (hacc : x ∉ acc) (hcs : x ∉ cs) :
    x ∉ normalizePercentCharsGo lh acc cs := by
  fun_induction normalizePercentCharsGo lh acc cs with
  | case1 acc =>
    intro hm
    exact hacc (List.mem_reverse.mp hm)
  | case2 acc h1 h2 rest v1 v2 hv2 hv1 b hunres c c' ih =>
    have hrest : x ∉ rest := fun hm =>
      hcs (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    have hc : c ≠ x := hx_unres b hunres
    have hc' : c' ≠ x := by
      cases lh
      · exact hc
      · exact toAsciiLowerChar_ne_of_ne_lower hc hx_low
    apply ih _ hrest
    simp only [List.mem_cons, not_or]
    exact ⟨hc'.symm, hacc⟩
  | case3 acc h1 h2 rest v1 v2 hv2 hv1 b _ ih =>
    have hrest : x ∉ rest := fun hm =>
      hcs (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    have h1lt := hexDigitVal_lt_16 hv1
    have h2lt := hexDigitVal_lt_16 hv2
    apply ih _ hrest
    simp only [List.mem_cons, not_or]
    exact ⟨(hx_hex _ h2lt).symm, (hx_hex _ h1lt).symm, hx_pct, hacc⟩
  | case4 acc h1 h2 rest _ ih =>
    have hrest : x ∉ h1 :: h2 :: rest := fun hm => hcs (List.mem_cons_of_mem _ hm)
    apply ih _ hrest
    simp only [List.mem_cons, not_or]
    exact ⟨hx_pct, hacc⟩
  | case5 acc c rest _ c' ih =>
    have hc : c ≠ x := fun heq => hcs (heq ▸ List.mem_cons_self)
    have hrest : x ∉ rest := fun hm => hcs (List.mem_cons_of_mem _ hm)
    have hc' : c' ≠ x := by
      cases lh
      · exact hc
      · exact toAsciiLowerChar_ne_of_ne_lower hc hx_low
    apply ih _ hrest
    simp only [List.mem_cons, not_or]
    exact ⟨hc'.symm, hacc⟩

private theorem normalizePercentChars_not_mem {lh : Bool} {x : Char} {cs : List Char}
    (hx_pct : x ≠ '%')
    (hx_low : x.toNat < 97 ∨ x.toNat > 122)
    (hx_hex : ∀ n, n < 16 → hexCharUpper n ≠ x)
    (hx_unres : ∀ b : UInt8, isUnreservedByte b = true → Char.ofNat b.toNat ≠ x)
    (hcs : x ∉ cs) :
    x ∉ normalizePercentChars lh cs :=
  normalizePercentCharsGo_not_mem lh x [] cs hx_pct hx_low hx_hex hx_unres (by simp) hcs

private theorem normalizePercent_not_mem_at {s : String} (lh : Bool) (h : '@' ∉ s.toList) :
    '@' ∉ (normalizePercent s lh).toList := by
  unfold normalizePercent
  rw [String.toList_ofList]
  exact normalizePercentChars_not_mem (by decide) (Or.inl (by decide))
    (fun _ hn => (hexCharUpper_ne_of_lt16 hn).2.2.2.1)
    (fun _ hb => (unreservedByte_ne_special hb).2.1) h

private theorem normalizePercent_not_mem_colon {s : String} (lh : Bool) (h : ':' ∉ s.toList) :
    ':' ∉ (normalizePercent s lh).toList := by
  unfold normalizePercent
  rw [String.toList_ofList]
  exact normalizePercentChars_not_mem (by decide) (Or.inl (by decide))
    (fun _ hn => (hexCharUpper_ne_of_lt16 hn).2.2.2.2.1)
    (fun _ hb => (unreservedByte_ne_special hb).2.2.1) h

private theorem normalizePercent_no_pct_eq_toAsciiLower {s : String} (h : '%' ∉ s.toList) :
    normalizePercent s true = toAsciiLower s := by
  unfold normalizePercent toAsciiLower
  congr 1
  have hgo : ∀ cs : List Char, '%' ∉ cs → normalizePercentChars true cs = cs.map toAsciiLowerChar := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      have hc : c ≠ '%' := fun heq => hcs (heq ▸ List.mem_cons_self)
      have hrest : '%' ∉ rest := fun hm => hcs (List.mem_cons_of_mem _ hm)
      rw [normalizePercentChars_cons_ne_pct true c rest hc, ih hrest]
      rfl
  exact hgo s.toList h

private theorem mem_takeWhile_imp {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => cases h
  | cons a tl ih =>
    unfold List.takeWhile at h
    cases hp : p a with
    | false => simp [hp] at h
    | true =>
      simp only [hp, List.mem_cons] at h
      rcases h with rfl | htl
      · exact hp
      · exact ih htl

private theorem isIpVFuture_no_pct {s : String} (h : isIpVFuture s = true) :
    '%' ∉ s.toList := by
  unfold isIpVFuture isRfc3986IpvFuture at h
  cases hlist : s.toList with
  | nil => simp [hlist] at h
  | cons v rest =>
    simp only [hlist] at h
    by_cases hv : (v == 'v' || v == 'V') = true
    · simp only [hv, ↓reduceIte] at h
      have hv_ne : v ≠ '%' := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with rfl | rfl <;> decide
      have hsplit : rest = rest.takeWhile isAsciiHexDigit ++ rest.dropWhile isAsciiHexDigit :=
        (List.takeWhile_append_dropWhile (p := isAsciiHexDigit) (l := rest)).symm
      have hhex_ne : '%' ∉ rest.takeWhile isAsciiHexDigit := by
        intro hm
        have hhd := mem_takeWhile_imp hm
        simp [isAsciiHexDigit, isAsciiDigit] at hhd
      cases hd : rest.dropWhile isAsciiHexDigit with
      | nil => simp [hd] at h
      | cons c tail =>
        by_cases hdot : c = '.'
        · subst hdot
          simp only [hd, Bool.and_eq_true] at h
          have htail_ne : '%' ∉ tail := by
            intro hm
            have hc := List.all_eq_true.mp h.2 '%' hm
            simp [isRfc3986RegNameChar, isAsciiAlphanum, isAsciiAlpha, isAsciiDigit] at hc
          rw [hsplit, hd]
          intro hm
          simp only [List.mem_cons, List.mem_append] at hm
          rcases hm with h0 | h1 | h2 | h3
          · exact hv_ne h0.symm
          · exact hhex_ne h1
          · exact (by decide : '%' ≠ '.') h2
          · exact htail_ne h3
        · simp only [hd] at h
          split at h
          · rename_i heq; exact absurd (List.cons.inj heq).1 hdot
          · cases h
    · simp [hv] at h

private theorem isAsciiDigit_ne_pct {c : Char} (h : isAsciiDigit c = true) : c ≠ '%' := by
  intro heq; subst heq; simp [isAsciiDigit] at h

private theorem hexDigitVal_ne_pct {c : Char} {v : UInt8} (h : hexDigitVal c = some v) : c ≠ '%' := by
  intro heq; subst heq; simp [hexDigitVal] at h

private theorem ipv6_readHex_no_pct (chars : Array Char) (fuel ptr val len : Nat) :
    let res := Ipv6Addr.parse.readHex chars ptr val len fuel
    res.1 = ptr + (res.2.2 - len) ∧ len ≤ res.2.2 ∧
    (∀ i, ptr ≤ i → i < res.1 → chars[i]? ≠ some '%') := by
  induction fuel generalizing ptr val len with
  | zero =>
    unfold Ipv6Addr.parse.readHex
    dsimp only
    exact ⟨by omega, Nat.le_refl _, fun _ h1 h2 => by omega⟩
  | succ fuel' ih =>
    unfold Ipv6Addr.parse.readHex
    dsimp only
    by_cases hlen : len ≥ 4
    · simp only [hlen, ↓reduceIte]
      exact ⟨by omega, Nat.le_refl _, fun _ h1 h2 => by omega⟩
    · simp only [hlen, ↓reduceIte]
      cases hc : chars[ptr]? with
      | none =>
        dsimp only
        exact ⟨by omega, Nat.le_refl _, fun _ h1 h2 => by omega⟩
      | some c =>
        dsimp only
        cases hd : hexDigitVal c with
        | none =>
          dsimp only
          exact ⟨by omega, Nat.le_refl _, fun _ h1 h2 => by omega⟩
        | some d =>
          dsimp only
          rcases ih (ptr + 1) (val * 16 + d.toNat) (len + 1) with ⟨heq, hle, hno⟩
          refine ⟨by omega, by omega, ?_⟩
          intro i h1 h2
          by_cases hi : i = ptr
          · subst hi
            rw [hc]
            intro hpeq
            exact hexDigitVal_ne_pct hd (Option.some.inj hpeq)
          · exact hno i (by omega) h2

private theorem ipv6_parseDigits_no_pct (chars : Array Char) (fuel ptr : Nat)
    (ipv4Piece : Option Nat) {v ptr2 : Nat}
    (h : Ipv6Addr.parseEmbeddedIpv4.parseDigits chars ptr fuel ipv4Piece = .ok (v, ptr2)) :
    ptr ≤ ptr2 ∧ (∀ i, ptr ≤ i → i < ptr2 → chars[i]? ≠ some '%') := by
  induction fuel generalizing ptr ipv4Piece with
  | zero =>
    unfold Ipv6Addr.parseEmbeddedIpv4.parseDigits at h
    cases ipv4Piece with
    | none => cases h
    | some v0 =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨Nat.le_refl _, fun _ h1 h2 => by omega⟩
  | succ fuel' ih =>
    unfold Ipv6Addr.parseEmbeddedIpv4.parseDigits at h
    cases hc : chars[ptr]? with
    | none =>
      rw [hc] at h
      cases ipv4Piece with
      | none => cases h
      | some v0 =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact ⟨Nat.le_refl _, fun _ h1 h2 => by omega⟩
    | some c =>
      rw [hc] at h
      by_cases hdig : isAsciiDigit c = true
      · simp only [hdig, ↓reduceIte] at h
        cases ipv4Piece with
        | none =>
          rcases ih (ptr + 1) _ h with ⟨hle, hno⟩
          refine ⟨by omega, ?_⟩
          intro i h1 h2
          by_cases hi : i = ptr
          · subst hi; rw [hc]; intro hpeq; exact isAsciiDigit_ne_pct hdig (Option.some.inj hpeq)
          · exact hno i (by omega) h2
        | some v0 =>
          cases v0 with
          | zero => cases h
          | succ v1 =>
            by_cases hgt : (v1 + 1) * 10 + (c.toNat - '0'.toNat) > 255
            · simp only [hgt, ↓reduceIte] at h
              cases h
            · simp only [hgt, ↓reduceIte] at h
              rcases ih (ptr + 1) _ h with ⟨hle, hno⟩
              refine ⟨by omega, ?_⟩
              intro i h1 h2
              by_cases hi : i = ptr
              · subst hi; rw [hc]; intro hpeq; exact isAsciiDigit_ne_pct hdig (Option.some.inj hpeq)
              · exact hno i (by omega) h2
      · simp only [hdig, Bool.false_eq_true, ↓reduceIte] at h
        cases ipv4Piece with
        | none => cases h
        | some v0 =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact ⟨Nat.le_refl _, fun _ h1 h2 => by omega⟩

private theorem ipv6_embeddedLoop_no_pct (chars : Array Char) (fuel ptr pieceIdx numbersSeen : Nat)
    (a : Array UInt16) {res : Array UInt16 × Nat}
    (h : Ipv6Addr.parseEmbeddedIpv4.loop chars ptr pieceIdx numbersSeen a fuel = .ok res) :
    ∀ i, ptr ≤ i → i < chars.size → chars[i]? ≠ some '%' := by
  induction fuel generalizing ptr pieceIdx numbersSeen a with
  | zero =>
    unfold Ipv6Addr.parseEmbeddedIpv4.loop at h
    intro i h1 h2
    have hlt : (ptr < chars.size || numbersSeen != 4) = true := by
      simp [show ptr < chars.size by omega]
    simp [hlt] at h
  | succ fuel' ih =>
    unfold Ipv6Addr.parseEmbeddedIpv4.loop at h
    by_cases hge : ptr ≥ chars.size
    · intro i h1 h2; omega
    · simp only [hge, ↓reduceIte] at h
      have hptr1 :
          ∃ ptr1,
            ((if numbersSeen > 0 then
                if chars[ptr]? == some '.' && numbersSeen < 4 then Except.ok (ptr + 1)
                else Except.error ParseError.invalidIpv6Address
              else Except.ok ptr) = Except.ok ptr1) ∧
            ((ptr1 = ptr) ∨ (ptr1 = ptr + 1 ∧ chars[ptr]? = some '.')) := by
        by_cases hns : numbersSeen > 0
        · simp only [hns, ↓reduceIte] at h ⊢
          by_cases hdot : (chars[ptr]? == some '.' && numbersSeen < 4) = true
          · simp only [hdot, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hdot
            exact ⟨ptr + 1, rfl, Or.inr ⟨rfl, hdot.1⟩⟩
          · simp [hdot] at h
        · simp only [hns, ↓reduceIte]
          exact ⟨ptr, rfl, Or.inl rfl⟩
      rcases hptr1 with ⟨ptr1, hptrEq, hptrRel⟩
      rw [hptrEq] at h
      dsimp only at h
      cases hc : chars[ptr1]? with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [hc] at h
        by_cases hdig : (!isAsciiDigit c) = true
        · simp [hdig] at h
        · simp only [hdig, Bool.false_eq_true, ↓reduceIte] at h
          cases hpd : Ipv6Addr.parseEmbeddedIpv4.parseDigits chars ptr1 (chars.size - ptr1 + 1) none with
          | error e => rw [hpd] at h; cases h
          | ok pair =>
            rcases pair with ⟨octet, ptr2⟩
            rw [hpd] at h
            dsimp only at h
            have hpd' := ipv6_parseDigits_no_pct chars (chars.size - ptr1 + 1) ptr1 none hpd
            have hrest := ih ptr2 _ _ _ h
            intro i h1 h2
            by_cases hi2 : ptr2 ≤ i
            · exact hrest i hi2 h2
            · rcases hptrRel with rfl | ⟨rfl, hdot⟩
              · exact hpd'.2 i h1 (by omega)
              · by_cases hi0 : i = ptr
                · subst hi0; rw [hdot]; decide
                · exact hpd'.2 i (by omega) (by omega)

private theorem ipv6_mainLoop_no_pct (chars : Array Char) (fuel ptr pieceIdx : Nat)
    (compress : Option Nat) (addr : Array UInt16)
    {res : Array UInt16 × Nat × Option Nat}
    (h : Ipv6Addr.parse.mainLoop chars ptr pieceIdx compress addr fuel = .ok res) :
    ∀ i, ptr ≤ i → i < chars.size → chars[i]? ≠ some '%' := by
  induction fuel generalizing ptr pieceIdx compress addr with
  | zero =>
    unfold Ipv6Addr.parse.mainLoop at h
    cases h
  | succ fuel' ih =>
    unfold Ipv6Addr.parse.mainLoop at h
    by_cases hge : ptr ≥ chars.size
    · intro i h1 h2; omega
    · simp only [hge, ↓reduceIte] at h
      by_cases h8 : (pieceIdx == 8) = true
      · simp [h8] at h
      · simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hcol : (chars[ptr]? == some ':') = true
        · simp only [hcol, ↓reduceIte] at h
          by_cases hcomp : compress.isSome = true
          · simp [hcomp] at h
          · simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at h
            have hrest := ih (ptr + 1) (pieceIdx + 1) (some (pieceIdx + 1)) addr h
            intro i h1 h2
            by_cases hi : i = ptr
            · subst hi; rw [beq_iff_eq.mp hcol]; decide
            · exact hrest i (by omega) h2
        · simp only [hcol, Bool.false_eq_true, ↓reduceIte] at h
          have hrhSpec := ipv6_readHex_no_pct chars 4 ptr 0 0
          cases hrh : Ipv6Addr.parse.readHex chars ptr 0 0 4 with
          | mk ptr1 pair =>
            rcases pair with ⟨val, len⟩
            rw [hrh] at h hrhSpec
            dsimp only at h hrhSpec
            cases hch : chars[ptr1]? with
            | none =>
              have hge1 : chars.size ≤ ptr1 := by
                cases hlt : decide (ptr1 < chars.size) with
                | false =>
                  simp only [decide_eq_false_iff_not] at hlt
                  omega
                | true =>
                  have hlt' : ptr1 < chars.size := of_decide_eq_true hlt
                  simp [Array.getElem?_eq_getElem hlt'] at hch
              intro i h1 h2
              exact hrhSpec.2.2 i h1 (by omega)
            | some c =>
              rw [hch] at h
              by_cases hdot : c = '.'
              · subst hdot
                by_cases hlen0 : (len == 0) = true
                · simp [hlen0] at h
                · simp only [hlen0, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hpi6 : pieceIdx > 6
                  · simp [hpi6] at h
                  · simp only [hpi6, ↓reduceIte] at h
                    have hrew : ptr1 - len = ptr := by omega
                    rw [hrew] at h
                    cases hemb : Ipv6Addr.parseEmbeddedIpv4 chars ptr pieceIdx addr with
                    | error e => rw [hemb] at h; cases h
                    | ok pair' =>
                      exact ipv6_embeddedLoop_no_pct chars (chars.size + 1) ptr pieceIdx 0 addr hemb
              · by_cases hcolon : c = ':'
                · subst hcolon
                  by_cases hge2 : ptr1 + 1 ≥ chars.size
                  · simp [hge2] at h
                  · simp only [hge2, ↓reduceIte] at h
                    have hrest := ih (ptr1 + 1) (pieceIdx + 1) compress _ h
                    intro i h1 h2
                    by_cases hlt1 : i < ptr1
                    · exact hrhSpec.2.2 i h1 hlt1
                    · by_cases heq1 : i = ptr1
                      · subst heq1; rw [hch]; decide
                      · exact hrest i (by omega) h2
                · exfalso
                  split at h
                  · rename_i heq; exact absurd (Option.some.inj heq) hdot
                  · rename_i heq; exact absurd (Option.some.inj heq) hcolon
                  · contradiction
                  · cases h

private theorem ipv6Parse_no_pct {s : String} {ip : Ipv6Addr} (h : Ipv6Addr.parse s = .ok ip) :
    '%' ∉ s.toList := by
  unfold Ipv6Addr.parse at h
  dsimp only at h
  generalize hcharsDef : s.toList.toArray = chars at h
  have hall : ∀ i, i < chars.size → chars[i]? ≠ some '%' := by
    by_cases h0 : (chars[0]? == some ':') = true
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : (chars[1]? != some ':') = true
      · simp [h1] at h
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        cases hml : Ipv6Addr.parse.mainLoop chars 2 1 (some 1) (Array.replicate 8 0) (chars.size + 2) with
        | error e => rw [hml] at h; cases h
        | ok res =>
          have hrest := ipv6_mainLoop_no_pct chars (chars.size + 2) 2 1 (some 1) (Array.replicate 8 0) hml
          intro i hi
          match i with
          | 0 => rw [beq_iff_eq.mp h0]; decide
          | 1 =>
            have h1eq : chars[1]? = some ':' :=
              bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h1)
            rw [h1eq]; decide
          | k + 2 => exact hrest (k + 2) (by omega) hi
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      cases hml : Ipv6Addr.parse.mainLoop chars 0 0 none (Array.replicate 8 0) (chars.size + 2) with
      | error e => rw [hml] at h; cases h
      | ok res =>
        have hrest := ipv6_mainLoop_no_pct chars (chars.size + 2) 0 0 none (Array.replicate 8 0) hml
        intro i hi
        exact hrest i (Nat.zero_le _) hi
  intro hmem
  rcases List.getElem_of_mem hmem with ⟨i, hi, hget⟩
  have hi' : i < chars.size := by rw [← hcharsDef, List.size_toArray]; exact hi
  have hget' : chars[i]? = some '%' := by
    rw [Array.getElem?_eq_getElem hi']
    subst hcharsDef
    exact congrArg some hget
  exact hall i hi' hget'

private theorem toAsciiLower_not_mem {s : String} {x : Char}
    (hx_low : x.toNat < 97 ∨ x.toNat > 122) (h : x ∉ s.toList) :
    x ∉ (toAsciiLower s).toList := by
  unfold toAsciiLower
  rw [String.toList_ofList, List.mem_map]
  rintro ⟨c, hcmem, hceq⟩
  exact toAsciiLowerChar_ne_of_ne_lower (fun hc => by subst hc; exact h hcmem) hx_low hceq

private theorem normalizePercent_head_ne_lbracket {s : String}
    (hhead : s.toList.head? ≠ some '[') (hval : validatePctEncoded s = .ok ()) :
    (normalizePercent s true).toList.head? ≠ some '[' := by
  unfold normalizePercent
  rw [String.toList_ofList]
  cases hlist : s.toList with
  | nil => simp [normalizePercentChars, normalizePercentCharsGo]
  | cons c rest =>
    rw [hlist] at hhead
    unfold validatePctEncoded at hval
    rw [hlist] at hval
    have hc : c ≠ '[' := fun heq => hhead (by simp [heq])
    by_cases hpct : c = '%'
    · subst hpct
      cases rest with
      | nil => simp [validatePctEncoded.go] at hval
      | cons h1 r1 =>
        cases r1 with
        | nil => simp [validatePctEncoded.go] at hval
        | cons h2 r2 =>
          simp only [validatePctEncoded.go] at hval
          by_cases hhex : (isAsciiHexDigit h1 && isAsciiHexDigit h2) = true
          · simp only [Bool.and_eq_true] at hhex
            rcases hexDigitVal_of_isAsciiHexDigit hhex.1 with ⟨v1, hv1, _⟩
            rcases hexDigitVal_of_isAsciiHexDigit hhex.2 with ⟨v2, hv2, _⟩
            rw [normalizePercentChars_pct true h1 h2 r2 hv1 hv2]
            dsimp only
            by_cases hun : isUnreservedByte (v1 * 16 + v2) = true
            · simp only [hun, ↓reduceIte, List.head?_cons, ne_eq, Option.some.injEq]
              exact toAsciiLowerChar_ne_of_ne_lower (unreservedByte_ne_special hun).2.2.2.1
                (Or.inl (by decide))
            · simp only [hun, Bool.false_eq_true, ↓reduceIte, List.head?_cons, ne_eq,
                Option.some.injEq]
              decide
          · simp [hhex] at hval
    · rw [normalizePercentChars_cons_ne_pct true c rest hpct]
      simp only [List.head?_cons, ne_eq, Option.some.injEq]
      exact toAsciiLowerChar_ne_of_ne_lower hc (Or.inl (by decide))

private def normHostPort (sc : Option String) (hostport : String) : String :=
  let (rawHost, port?) := splitHostPort hostport
  let normHost := normalizePercent rawHost true
  let portSuffix :=
    match port? with
    | none => ""
    | some p =>
      let isDefault :=
        match defaultPort? sc, canonicalPortDigits p with
        | some dp, some cp => dp == cp
        | _, _ => false
      if p.isEmpty || isDefault then ""
      else ":" ++ p
  normHost ++ portSuffix

private def validateHostPort (allowIri : Bool) (hostport : String) : Except ParseError Unit :=
  match hostport.toList with
  | '[' :: rest =>
    match splitOnceGo ']' [] rest with
    | none => .error .invalidIpv6Address
    | some (inner, afterClose) => do
      if !isIpVFuture inner then
        match Ipv6Addr.parse inner with
        | .ok _ => pure ()
        | .error e => .error e
      match afterClose.toList with
      | [] => .ok ()
      | ':' :: portChars =>
        if portChars.all isAsciiDigit then .ok ()
        else .error .invalidPort
      | _ => .error .invalidAuthority
  | _ =>
    match splitOnce hostport ':' with
    | some (h, p) =>
      if !p.toList.all isAsciiDigit then
        .error .invalidPort
      else
        validateCharsWithPct
          (fun c => isRfc3986RegNameChar c || (allowIri && isUcsChar c)) h.toList
    | none =>
      validateCharsWithPct
        (fun c => isRfc3986RegNameChar c || (allowIri && isUcsChar c)) hostport.toList

private theorem splitHostPort_no_at {hp : String} (h : '@' ∉ hp.toList) :
    '@' ∉ (splitHostPort hp).1.toList ∧
    (∀ p, (splitHostPort hp).2 = some p → '@' ∉ p.toList) := by
  unfold splitHostPort
  split
  · rename_i rest hlist
    cases hsp : splitOnceGo ']' ['['] rest with
    | none => exact ⟨h, by intro _ hn; cases hn⟩
    | some p =>
      rcases p with ⟨bp, ac⟩
      have hrec := splitOnceGo_reconstruct hsp
      have hno : '@' ∉ bp.toList ∧ '@' ∉ ac.toList := by
        have hhp : '@' ∉ '[' :: rest := hlist ▸ h
        have hrev : (['['] : List Char).reverse ++ rest = '[' :: rest := rfl
        rw [hrev] at hrec
        rw [← hrec] at hhp
        exact ⟨fun hm => hhp (List.mem_append_left _ hm),
          fun hm => hhp (List.mem_append_right _ (List.mem_cons_of_mem _ hm))⟩
      have hhost : '@' ∉ (bp ++ "]").toList := by
        simp only [String.toList_append, List.mem_append, not_or]
        exact ⟨hno.1, by decide⟩
      dsimp only
      split
      · rename_i portChars hac
        refine ⟨hhost, ?_⟩
        intro port hpeq
        simp only [Option.some.injEq] at hpeq
        subst hpeq
        rw [String.toList_ofList]
        intro hm
        exact hno.2 (hac ▸ List.mem_cons_of_mem _ hm)
      · exact ⟨hhost, by intro _ hn; cases hn⟩
  · cases hsp : splitOnce hp ':' with
    | none => exact ⟨h, by intro _ hn; cases hn⟩
    | some p =>
      rcases p with ⟨h', p'⟩
      have ⟨hh', hp'⟩ := splitOnce_no_char h hsp
      exact ⟨hh', by intro q hq; cases hq; exact hp'⟩

private theorem normHostPort_no_at (sc : Option String) {hp : String} (h : '@' ∉ hp.toList) :
    '@' ∉ (normHostPort sc hp).toList := by
  unfold normHostPort
  have hsh := splitHostPort_no_at h
  cases hshp : splitHostPort hp with
  | mk rawHost port? =>
    rw [hshp] at hsh
    dsimp only at hsh ⊢
    have hnormHost : '@' ∉ (normalizePercent rawHost true).toList :=
      normalizePercent_not_mem_at true hsh.1
    have hportSuf : '@' ∉ (match port? with
        | none => ""
        | some p =>
          let isDefault :=
            match defaultPort? sc, canonicalPortDigits p with
            | some dp, some cp => dp == cp
            | _, _ => false
          if p.isEmpty || isDefault then ""
          else ":" ++ p).toList := by
      cases port? with
      | none => simp
      | some p =>
        dsimp only
        generalize
          (match defaultPort? sc, canonicalPortDigits p with
            | some dp, some cp => dp == cp
            | _, _ => false) = isDef
        by_cases hcond : (p.isEmpty || isDef) = true
        · simp [hcond]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, String.toList_append,
            List.mem_append, not_or]
          exact ⟨by decide, hsh.2 p rfl⟩
    simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨hnormHost, hportSuf⟩

private theorem normHostPort_idempotent {allowIri : Bool} (sc : Option String)
    (hp : String) (hval : validateHostPort allowIri hp = .ok ()) :
    normHostPort sc (normHostPort sc hp) = normHostPort sc hp := by
  unfold validateHostPort at hval
  cases hlist : hp.toList with
  | nil =>
    have hpEmpty : hp = "" := string_eq_of_toList_eq hlist
    subst hpEmpty
    rfl
  | cons c rest =>
    by_cases hbr : c = '['
    · subst hbr
      simp only [hlist] at hval
      cases hsp : splitOnceGo ']' [] rest with
      | none => simp [hsp] at hval
      | some p =>
        rcases p with ⟨inner, afterClose⟩
        rw [hsp] at hval
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hval
        have hinnerNoClose : ']' ∉ inner.toList := splitOnceGo_fst_no_sep (by simp) hsp
        have hinnerNoPct : '%' ∉ inner.toList := by
          cases hvf : isIpVFuture inner with
          | true => exact isIpVFuture_no_pct hvf
          | false =>
            simp only [hvf, Bool.not_false, ↓reduceIte] at hval
            cases hip : Ipv6Addr.parse inner with
            | error e => simp [hip] at hval
            | ok ip => exact ipv6Parse_no_pct hip
        have hsp2 : splitOnceGo ']' ['['] rest = some ("[" ++ inner, afterClose) := by
          have h := splitOnceGo_append_acc ']' [] ['['] rest
          simpa [hsp] using h
        have hsplit : splitHostPort hp =
            ("[" ++ inner ++ "]",
              match afterClose.toList with
              | ':' :: portChars => some (String.ofList portChars)
              | _ => none) := by
          unfold splitHostPort
          simp only [hlist, hsp2]
          split <;> simp [*]
        have hhostNoPct : '%' ∉ ("[" ++ inner ++ "]").toList := by
          simp only [String.toList_append, List.mem_append, not_or]
          exact ⟨⟨by decide, hinnerNoPct⟩, by decide⟩
        have hnormHost : normalizePercent ("[" ++ inner ++ "]") true =
            "[" ++ toAsciiLower inner ++ "]" := by
          rw [normalizePercent_no_pct_eq_toAsciiLower hhostNoPct]
          apply string_eq_of_toList_eq
          simp [toAsciiLower, toAsciiLowerChar]
        have hlowNoClose : ']' ∉ (toAsciiLower inner).toList :=
          toAsciiLower_not_mem (Or.inl (by decide)) hinnerNoClose
        have hlowIdem : toAsciiLower (toAsciiLower inner) = toAsciiLower inner :=
          toAsciiLower_idempotent inner
        have hlowNoPct : '%' ∉ (toAsciiLower inner).toList :=
          toAsciiLower_not_mem (Or.inl (by decide)) hinnerNoPct
        have hhost2Norm : normalizePercent ("[" ++ toAsciiLower inner ++ "]") true =
            "[" ++ toAsciiLower inner ++ "]" := by
          have hnp2 : '%' ∉ ("[" ++ toAsciiLower inner ++ "]").toList := by
            simp only [String.toList_append, List.mem_append, not_or]
            exact ⟨⟨by decide, hlowNoPct⟩, by decide⟩
          rw [normalizePercent_no_pct_eq_toAsciiLower hnp2]
          apply string_eq_of_toList_eq
          have hl := congrArg String.toList hlowIdem
          simp [toAsciiLower, toAsciiLowerChar] at hl ⊢
          exact hl
        have hafterValid :
            (match afterClose.toList with
            | [] => .ok ()
            | ':' :: portChars =>
              if portChars.all isAsciiDigit then .ok () else .error ParseError.invalidPort
            | _ => .error ParseError.invalidAuthority) = Except.ok () := by
          by_cases hvf : (!isIpVFuture inner) = true
          · simp only [hvf, ↓reduceIte] at hval
            cases hip : Ipv6Addr.parse inner with
            | error e => simp [hip] at hval
            | ok ip => simpa [hip] using hval
          · simpa [hvf] using hval
        have hstep1 : normHostPort sc hp =
            "[" ++ toAsciiLower inner ++ "]" ++
              match (match afterClose.toList with
                | ':' :: portChars => some (String.ofList portChars)
                | _ => none) with
              | none => ""
              | some p =>
                let isDefault :=
                  match defaultPort? sc, canonicalPortDigits p with
                  | some dp, some cp => dp == cp
                  | _, _ => false
                if p.isEmpty || isDefault then ""
                else ":" ++ p := by
          unfold normHostPort
          rw [hsplit]
          dsimp only
          rw [hnormHost]
        rw [hstep1]
        have hsplitBare : splitHostPort ("[" ++ toAsciiLower inner ++ "]") =
            ("[" ++ toAsciiLower inner ++ "]", none) := by
          unfold splitHostPort
          have hl2 : ("[" ++ toAsciiLower inner ++ "]").toList =
              '[' :: ((toAsciiLower inner).toList ++ [']']) := by
            simp [String.toList_append]
          simp only [hl2]
          have hgo2 := splitOnceGo_append_sep (sep := ']') ['['] (toAsciiLower inner).toList [] hlowNoClose
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append] at hgo2
          rw [hgo2]
          simp
        cases hac : afterClose.toList with
        | nil =>
          simp only [String.append_empty]
          unfold normHostPort
          rw [hsplitBare]
          simp only [String.append_empty]
          exact hhost2Norm
        | cons ac0 portChars =>
          rw [hac] at hafterValid
          by_cases hcol : ac0 = ':'
          · subst hcol
            dsimp only at hafterValid ⊢
            let p := String.ofList portChars
            by_cases hstrip :
                ((String.ofList portChars).isEmpty ||
                  (match defaultPort? sc, canonicalPortDigits (String.ofList portChars) with
                  | some dp, some cp => dp == cp
                  | _, _ => false)) = true
            · simp only [hstrip, ↓reduceIte, String.append_empty]
              unfold normHostPort
              rw [hsplitBare]
              simp only [String.append_empty]
              exact hhost2Norm
            · have hstripF :
                  ((String.ofList portChars).isEmpty ||
                    (match defaultPort? sc, canonicalPortDigits (String.ofList portChars) with
                    | some dp, some cp => dp == cp
                    | _, _ => false)) = false := Bool.eq_false_iff.mpr hstrip
              simp only [hstripF, Bool.false_eq_true, ↓reduceIte]
              unfold normHostPort
              have hsplitPort : splitHostPort ("[" ++ toAsciiLower inner ++ "]" ++ (":" ++ p)) =
                  ("[" ++ toAsciiLower inner ++ "]", some p) := by
                unfold splitHostPort
                have hl2 : ("[" ++ toAsciiLower inner ++ "]" ++ (":" ++ p)).toList =
                    '[' :: ((toAsciiLower inner).toList ++ ']' :: ':' :: portChars) := by
                  simp [p, String.toList_append, List.append_assoc]
                simp only [hl2]
                have hgo2 := splitOnceGo_append_sep (sep := ']') ['['] (toAsciiLower inner).toList
                  (':' :: portChars) hlowNoClose
                simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                  List.singleton_append] at hgo2
                rw [hgo2]
                simp [p]
              rw [hsplitPort]
              dsimp only [p]
              simp only [hstripF, Bool.false_eq_true, ↓reduceIte]
              rw [hhost2Norm]
          · exfalso
            split at hafterValid
            · contradiction
            · rename_i heq; exact absurd (List.cons.inj heq).1 hcol
            · cases hafterValid
    · -- Non-bracketed host[:port]
      have hnotBr : ∀ {α : Type} (f : List Char → α) (b : α),
          (match hp.toList with | '[' :: r => f r | _ => b) = b := by
        intro α f b
        rw [hlist]
        split
        · rename_i heq; exact absurd (List.cons.inj heq).1 hbr
        · rfl
      rw [hnotBr] at hval
      have hsplit : splitHostPort hp =
          match splitOnce hp ':' with
          | some (h, p) => (h, some p)
          | none => (hp, none) := by
        unfold splitHostPort
        exact hnotBr _ _
      cases hsp : splitOnce hp ':' with
      | none =>
        rw [hsp] at hval
        have hnoCol : ':' ∉ hp.toList := by
          intro hm
          have hcontra : ∀ before cs, ':' ∈ cs → splitOnceGo ':' before cs ≠ none := by
            intro before cs hm0
            induction cs generalizing before with
            | nil => cases hm0
            | cons x xs ih =>
              unfold splitOnceGo
              by_cases hx : x = ':'
              · subst hx; simp
              · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
                cases hm0 with
                | head => exact absurd rfl hx
                | tail _ hmr => exact ih (x :: before) hmr
          exact hcontra [] hp.toList hm hsp
        have hvPct : validatePctEncoded hp = .ok () :=
          validatePctEncoded_of_validateCharsWithPct hval
        have hnormNoCol : ':' ∉ (normalizePercent hp true).toList :=
          normalizePercent_not_mem_colon true hnoCol
        have hnormHead : (normalizePercent hp true).toList.head? ≠ some '[' :=
          normalizePercent_head_ne_lbracket (by simp [hlist, hbr]) hvPct
        have hstep1 : normHostPort sc hp = normalizePercent hp true := by
          unfold normHostPort
          rw [hsplit, hsp]
          simp
        rw [hstep1]
        unfold normHostPort
        have hsplit2 : splitHostPort (normalizePercent hp true) =
            (normalizePercent hp true, none) := by
          unfold splitHostPort
          cases hl2 : (normalizePercent hp true).toList with
          | nil =>
            simp [show splitOnce (normalizePercent hp true) ':' = none from
              splitOnceGo_none_of_not_mem hnormNoCol]
          | cons c2 r2 =>
            have hc2 : c2 ≠ '[' := fun heq => hnormHead (by simp [hl2, heq])
            split
            · rename_i heq; exact absurd (List.cons.inj heq).1 hc2
            · simp [show splitOnce (normalizePercent hp true) ':' = none from
                splitOnceGo_none_of_not_mem hnormNoCol]
        rw [hsplit2]
        simp only [String.append_empty]
        exact normalizePercent_idempotent true hvPct
      | some pair =>
        rcases pair with ⟨h, p⟩
        rw [hsp] at hval
        have hdigs : p.toList.all isAsciiDigit = true := by
          by_cases hd : (!p.toList.all isAsciiDigit) = true
          · simp [hd] at hval
          · simpa using hd
        have hvalH : validateCharsWithPct
            (fun ch => isRfc3986RegNameChar ch || (allowIri && isUcsChar ch)) h.toList = .ok () := by
          simpa [hdigs] using hval
        have hvPct : validatePctEncoded h = .ok () :=
          validatePctEncoded_of_validateCharsWithPct hvalH
        have hhNoCol : ':' ∉ h.toList := splitOnceGo_fst_no_sep (by simp) hsp
        have hnormNoCol : ':' ∉ (normalizePercent h true).toList :=
          normalizePercent_not_mem_colon true hhNoCol
        have hhHead : h.toList.head? ≠ some '[' := by
          have hrec := splitOnce_reconstruct_list hsp
          cases hhl : h.toList with
          | nil => simp
          | cons ch th =>
            rw [hhl, hlist] at hrec
            have hce : ch = c := (List.cons.inj hrec).1
            simp [hce, hbr]
        have hnormHead : (normalizePercent h true).toList.head? ≠ some '[' :=
          normalizePercent_head_ne_lbracket hhHead hvPct
        let isDef :=
          match defaultPort? sc, canonicalPortDigits p with
          | some dp, some cp => dp == cp
          | _, _ => false
        have hstep1 : normHostPort sc hp =
            normalizePercent h true ++ (if p.isEmpty || isDef then "" else ":" ++ p) := by
          unfold normHostPort
          rw [hsplit, hsp]
        rw [hstep1]
        by_cases hstrip : (p.isEmpty || isDef) = true
        · simp only [hstrip, ↓reduceIte, String.append_empty]
          unfold normHostPort
          have hsplit2 : splitHostPort (normalizePercent h true) =
              (normalizePercent h true, none) := by
            unfold splitHostPort
            cases hl2 : (normalizePercent h true).toList with
            | nil =>
              simp [show splitOnce (normalizePercent h true) ':' = none from
                splitOnceGo_none_of_not_mem hnormNoCol]
            | cons c2 r2 =>
              have hc2 : c2 ≠ '[' := fun heq => hnormHead (by simp [hl2, heq])
              split
              · rename_i heq; exact absurd (List.cons.inj heq).1 hc2
              · simp [show splitOnce (normalizePercent h true) ':' = none from
                  splitOnceGo_none_of_not_mem hnormNoCol]
          rw [hsplit2]
          simp only [String.append_empty]
          exact normalizePercent_idempotent true hvPct
        · have hstripF : (p.isEmpty || isDef) = false := Bool.eq_false_iff.mpr hstrip
          simp only [hstripF, Bool.false_eq_true, ↓reduceIte]
          unfold normHostPort
          have hheadOut : (normalizePercent h true ++ (":" ++ p)).toList.head? ≠ some '[' := by
            cases hl2 : (normalizePercent h true).toList with
            | nil => simp [String.toList_append, hl2]
            | cons c2 r2 =>
              have hc2 : c2 ≠ '[' := fun heq => hnormHead (by simp [hl2, heq])
              simp [String.toList_append, hl2, hc2]
          have hsp2 : splitOnce (normalizePercent h true ++ (":" ++ p)) ':' =
              some (normalizePercent h true, p) := by
            have h' := splitOnce_append_sep (sep := ':') (a := normalizePercent h true) (b := p) hnormNoCol
            simpa [String.append_assoc] using h'
          have hsplit2 : splitHostPort (normalizePercent h true ++ (":" ++ p)) =
              (normalizePercent h true, some p) := by
            unfold splitHostPort
            cases hl2 : (normalizePercent h true ++ (":" ++ p)).toList with
            | nil => simp [hsp2]
            | cons c2 r2 =>
              have hc2 : c2 ≠ '[' := fun heq => hheadOut (by simp [hl2, heq])
              split
              · rename_i heq; exact absurd (List.cons.inj heq).1 hc2
              · rw [hsp2]
          rw [hsplit2]
          dsimp only
          have hstripF2 :
              (p.isEmpty ||
                (match defaultPort? sc, canonicalPortDigits p with
                | some dp, some cp => dp == cp
                | _, _ => false)) = false := hstripF
          simp only [hstripF2, Bool.false_eq_true, ↓reduceIte]
          rw [normalizePercent_idempotent true hvPct]

/-- Authority normalization is idempotent on any strictly valid RFC 3986 or RFC 3987 authority. -/
theorem normalizeAuthority_idempotent {allowIri : Bool} (sc : Option String) {auth : String}
    (h : validateAuthority allowIri auth = .ok ()) :
    normalizeAuthority sc (normalizeAuthority sc auth) = normalizeAuthority sc auth := by
  have hnaEq : ∀ s, normalizeAuthority sc s =
      match splitOnce s '@' with
      | some (ui, hp) => normalizePercent ui false ++ "@" ++ normHostPort sc hp
      | none => normHostPort sc s := by
    intro s
    unfold normalizeAuthority normHostPort
    cases splitOnce s '@' with
    | none =>
      cases hshp : splitHostPort s with
      | mk rawHost port? =>
        simp only [hshp, String.empty_append]
        rfl
    | some pair =>
      rcases pair with ⟨ui, hp⟩
      cases hshp : splitHostPort hp with
      | mk rawHost port? =>
        simp only [hshp, String.append_assoc]
        rfl
  cases hsp : splitOnce auth '@' with
  | none =>
    have hnoAt : '@' ∉ auth.toList := by
      intro hm
      have hcontra : ∀ before cs, '@' ∈ cs → splitOnceGo '@' before cs ≠ none := by
        intro before cs hm0
        induction cs generalizing before with
        | nil => cases hm0
        | cons x xs ih =>
          unfold splitOnceGo
          by_cases hx : x = '@'
          · subst hx; simp
          · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
            cases hm0 with
            | head => exact absurd rfl hx
            | tail _ hmr => exact ih (x :: before) hmr
      exact hcontra [] auth.toList hm hsp
    have hvalHp : validateHostPort allowIri auth = .ok () := by
      unfold validateAuthority at h
      rw [hsp] at h
      exact h
    rw [hnaEq auth, hsp]
    dsimp only
    have hnoAtOut : '@' ∉ (normHostPort sc auth).toList := normHostPort_no_at sc hnoAt
    rw [hnaEq (normHostPort sc auth),
      show splitOnce (normHostPort sc auth) '@' = none from splitOnceGo_none_of_not_mem hnoAtOut]
    exact normHostPort_idempotent sc auth hvalHp
  | some pair =>
    rcases pair with ⟨ui, hp⟩
    have huiNoAt : '@' ∉ ui.toList := splitOnceGo_fst_no_sep (by simp) hsp
    have hval' := h
    unfold validateAuthority at hval'
    rw [hsp] at hval'
    dsimp only [Bind.bind, Except.bind] at hval'
    cases huiVal : validateCharsWithPct (fun c => isUserinfoChar c || (allowIri && isUcsChar c))
        ui.toList with
    | error e => rw [huiVal] at hval'; cases hval'
    | ok _ =>
      rw [huiVal] at hval'
      have hvalHp : validateHostPort allowIri hp = .ok () := hval'
      have huiPct : validatePctEncoded ui = .ok () :=
        validatePctEncoded_of_validateCharsWithPct huiVal
      have hnormUiNoAt : '@' ∉ (normalizePercent ui false).toList :=
        normalizePercent_not_mem_at false huiNoAt
      have hnormUiIdem : normalizePercent (normalizePercent ui false) false =
          normalizePercent ui false := normalizePercent_idempotent false huiPct
      have hspOut : splitOnce (normalizePercent ui false ++ "@" ++ normHostPort sc hp) '@' =
          some (normalizePercent ui false, normHostPort sc hp) :=
        splitOnce_append_sep (sep := '@') hnormUiNoAt
      rw [hnaEq auth, hsp]
      dsimp only
      rw [hnaEq, hspOut]
      dsimp only
      rw [hnormUiIdem, normHostPort_idempotent sc hp hvalHp]

private theorem validatePctEncoded_append {a b : List Char}
    (ha : validatePctEncoded.go a = .ok ()) (hb : validatePctEncoded.go b = .ok ()) :
    validatePctEncoded.go (a ++ b) = .ok () := by
  fun_induction validatePctEncoded.go a with
  | case1 => exact hb
  | case2 h1 h2 rest hhex ih =>
    simp only [List.cons_append, validatePctEncoded.go, hhex, ↓reduceIte]
    exact ih ha
  | case3 _ _ _ _ => simp at ha
  | case4 _ _ => simp at ha
  | case5 c rest _ hno2 ih =>
    have hcn : c ≠ '%' := hno2
    have hstep : validatePctEncoded.go (c :: (rest ++ b)) = validatePctEncoded.go (rest ++ b) := by
      conv => lhs; unfold validatePctEncoded.go
      split
      · contradiction
      · rename_i heq; exact absurd (List.cons.inj heq).1 hcn
      · rename_i heq; exact absurd (List.cons.inj heq).1 hcn
      · rename_i heq; rcases List.cons.inj heq with ⟨rfl, rfl⟩; rfl
    simp only [List.cons_append]
    rw [hstep]
    exact ih ha

private theorem validatePath_implies_validatePctEncoded {allowIri hasScheme hasAuth : Bool}
    {path : String} (h : validatePath allowIri hasScheme hasAuth path = .ok ()) :
    validatePctEncoded path = .ok () := by
  unfold validatePath at h
  by_cases ha : hasAuth = true
  · simp only [ha, ↓reduceIte] at h
    by_cases he : path.isEmpty = true
    · have hp : path = "" := by
        cases hl : path.toList with
        | nil => exact string_eq_of_toList_eq hl
        | cons _ _ => simp [String.isEmpty, String.utf8ByteSize_eq_zero_iff] at he; subst he; simp at hl
      subst hp; rfl
    · simp only [he] at h
      by_cases hp : hasPrefix path "/" = true
      · simp only [hp, ↓reduceIte] at h
        exact validatePctEncoded_of_validateCharsWithPct h
      · simp [hp] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hs : hasScheme = true
    · simp only [hs, ↓reduceIte] at h
      by_cases he : path.isEmpty = true
      · have hp : path = "" := by
          cases hl : path.toList with
          | nil => exact string_eq_of_toList_eq hl
          | cons _ _ => simp [String.isEmpty, String.utf8ByteSize_eq_zero_iff] at he; subst he; simp at hl
        subst hp; rfl
      · simp only [he] at h
        by_cases h2 : hasPrefix path "//" = true
        · simp [h2] at h
        · simp only [h2] at h
          exact validatePctEncoded_of_validateCharsWithPct h
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      by_cases he : path.isEmpty = true
      · have hp : path = "" := by
          cases hl : path.toList with
          | nil => exact string_eq_of_toList_eq hl
          | cons _ _ => simp [String.isEmpty, String.utf8ByteSize_eq_zero_iff] at he; subst he; simp at hl
        subst hp; rfl
      · simp only [he] at h
        by_cases h2 : hasPrefix path "//" = true
        · simp [h2] at h
        · simp only [h2] at h
          by_cases h1 : hasPrefix path "/" = true
          · simp only [h1, ↓reduceIte] at h
            exact validatePctEncoded_of_validateCharsWithPct h
          · simp only [h1] at h
            cases hsp : splitOnce path '/' with
            | none =>
              simp only [hsp] at h
              exact validatePctEncoded_of_validateCharsWithPct h
            | some pair =>
              rcases pair with ⟨firstSeg, rest⟩
              rw [hsp] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              dsimp only [Bind.bind, Except.bind] at h
              cases hf : validateCharsWithPct
                  (fun c => (isPcharNoPct c || (allowIri && isUcsChar c)) && c != ':')
                  firstSeg.toList with
              | error e => rw [hf] at h; cases h
              | ok _ =>
                rw [hf] at h
                have h1p := validatePctEncoded_of_validateCharsWithPct hf
                have h2p := validatePctEncoded_of_validateCharsWithPct h
                have hrec := splitOnce_reconstruct_list hsp
                unfold validatePctEncoded
                rw [← hrec]
                apply validatePctEncoded_append h1p
                exact h2p

/-- RFC 3986 §6.2.2–§6.2.3 {name}`normalizeReference` is idempotent on any strictly valid
RFC 3986 or RFC 3987 {name}`Reference`. -/
theorem normalizeReference_idempotent {allowIri : Bool} {u : Reference}
    (h : validateReference allowIri u = .ok ()) :
    normalizeReference (normalizeReference u) = normalizeReference u := by
  rcases u with ⟨scheme, authority, path, query, fragment⟩
  unfold validateReference at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  have hTail :
      (∀ auth, authority = some auth → validateAuthority allowIri auth = .ok ()) ∧
      validatePath allowIri scheme.isSome authority.isSome path = .ok () ∧
      (∀ q, query = some q → validatePctEncoded q = .ok ()) := by
    have hAfterScheme :
        (do
          match authority with
          | some auth => validateAuthority allowIri auth
          | none => pure ()
          validatePath allowIri scheme.isSome authority.isSome path
          match query with
          | some q =>
            validateCharsWithPct
              (fun c => isQueryOrFragChar c || (allowIri && (isUcsChar c || isIPrivate c)))
              q.toList
          | none => pure ()
          match fragment with
          | some f =>
            validateCharsWithPct
              (fun c => isQueryOrFragChar c || (allowIri && isUcsChar c)) f.toList
          | none => pure ()) = Except.ok () := by
      cases scheme with
      | none => exact h
      | some sc =>
        cases hsc : sc.toList with
        | nil => simp [hsc] at h
        | cons c cs =>
          simp only [hsc] at h
          by_cases hbad : (!(isSchemeFirst c && cs.all isSchemeChar)) = true
          · simp [hbad] at h
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
            exact h
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hAfterScheme
    have hAuthOk : ∀ auth, authority = some auth → validateAuthority allowIri auth = .ok () := by
      intro auth ha
      subst ha
      cases hva : validateAuthority allowIri auth with
      | error e => simp [hva] at hAfterScheme
      | ok _ => rfl
    have hAfterAuth :
        (do
          validatePath allowIri scheme.isSome authority.isSome path
          match query with
          | some q =>
            validateCharsWithPct
              (fun c => isQueryOrFragChar c || (allowIri && (isUcsChar c || isIPrivate c)))
              q.toList
          | none => pure ()
          match fragment with
          | some f =>
            validateCharsWithPct
              (fun c => isQueryOrFragChar c || (allowIri && isUcsChar c)) f.toList
          | none => pure ()) = Except.ok () := by
      cases authority with
      | none => exact hAfterScheme
      | some auth =>
        simp only [hAuthOk auth rfl] at hAfterScheme
        exact hAfterScheme
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hAfterAuth
    cases hvp : validatePath allowIri scheme.isSome authority.isSome path with
    | error e => simp [hvp] at hAfterAuth
    | ok _ =>
      rw [hvp] at hAfterAuth
      refine ⟨hAuthOk, rfl, ?_⟩
      intro q hq
      subst hq
      cases hvq : validateCharsWithPct
          (fun c => isQueryOrFragChar c || (allowIri && (isUcsChar c || isIPrivate c))) q.toList with
      | error e => simp [hvq] at hAfterAuth
      | ok _ => exact validatePctEncoded_of_validateCharsWithPct hvq
  rcases hTail with ⟨hAuthOk, hPathOk, hQueryOk⟩
  have hPathPct : validatePctEncoded path = .ok () :=
    validatePath_implies_validatePctEncoded hPathOk
  unfold normalizeReference
  dsimp only
  have hSchemeIdem : (scheme.map toAsciiLower).map toAsciiLower = scheme.map toAsciiLower := by
    cases scheme with
    | none => rfl
    | some sc => simp [toAsciiLower_idempotent]
  have hAuthIdem :
      (authority.map (normalizeAuthority (scheme.map toAsciiLower))).map
        (normalizeAuthority ((scheme.map toAsciiLower).map toAsciiLower)) =
      authority.map (normalizeAuthority (scheme.map toAsciiLower)) := by
    rw [hSchemeIdem]
    cases authority with
    | none => rfl
    | some auth =>
      simp only [Option.map_some, Option.some.injEq]
      exact normalizeAuthority_idempotent (scheme.map toAsciiLower) (hAuthOk auth rfl)
  have hQueryIdem :
      (query.map (fun q => normalizePercent q false)).map (fun q => normalizePercent q false) =
      query.map (fun q => normalizePercent q false) := by
    cases query with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.some.injEq]
      exact normalizePercent_idempotent false (hQueryOk q rfl)
  have hCondEq :
      ((scheme.map toAsciiLower).isSome ||
        (authority.map (normalizeAuthority (scheme.map toAsciiLower))).isSome) =
      (scheme.isSome || authority.isSome) := by
    simp
  have hPathIdem :
      (if ((scheme.map toAsciiLower).isSome ||
          (authority.map (normalizeAuthority (scheme.map toAsciiLower))).isSome) = true then
        removeDotSegments
          (normalizePercent
            (if (scheme.isSome || authority.isSome) = true then
              removeDotSegments (normalizePercent path false)
            else normalizePercent path false) false)
      else
        normalizePercent
          (if (scheme.isSome || authority.isSome) = true then
            removeDotSegments (normalizePercent path false)
          else normalizePercent path false) false) =
      (if (scheme.isSome || authority.isSome) = true then
        removeDotSegments (normalizePercent path false)
      else normalizePercent path false) := by
    rw [hCondEq]
    by_cases hc : (scheme.isSome || authority.isSome) = true
    · simp only [hc, ↓reduceIte]
      have hNormPct : IsPctNormalized false (normalizePercent path false).toList := by
        unfold normalizePercent
        rw [String.toList_ofList]
        exact isPctNormalized_normalizePercentChars_of_validate hPathPct
      have hDotsPct : IsPctNormalized false (removeDotSegments (normalizePercent path false)).toList :=
        isPctNormalized_removeDotSegments hNormPct
      have hPctNoop : normalizePercent (removeDotSegments (normalizePercent path false)) false =
          removeDotSegments (normalizePercent path false) := by
        rw [show normalizePercent (removeDotSegments (normalizePercent path false)) false =
            String.ofList (normalizePercentChars false
              (removeDotSegments (normalizePercent path false)).toList) from rfl,
          normalizePercentChars_of_isPctNormalized hDotsPct, String.ofList_toList]
      rw [hPctNoop]
      exact removeDotSegments_idempotent _
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact normalizePercent_idempotent false hPathPct
  exact Reference.ext hSchemeIdem hAuthIdem hPathIdem hQueryIdem rfl

/-- {name}`normalizeReference` is idempotent on every {name}`Reference` accepted by {name}`parseStrict`. -/
theorem normalizeReference_idempotent_of_parseStrict {s : String} {u : Reference}
    (h : parseStrict s = .ok u) :
    normalizeReference (normalizeReference u) = normalizeReference u := by
  unfold parseStrict at h
  cases hv : validateReference false (parse s) with
  | error e => simp [hv, Bind.bind, Except.bind] at h
  | ok _ =>
    simp only [hv, Bind.bind, Except.bind, Except.ok.injEq] at h
    subst h
    exact normalizeReference_idempotent hv

/-- {name}`normalizeReference` is idempotent on every {name}`Reference` accepted by {name}`parseIriReference`. -/
theorem normalizeReference_idempotent_of_parseIriReference {s : String} {u : Reference}
    (h : parseIriReference s = .ok u) :
    normalizeReference (normalizeReference u) = normalizeReference u := by
  unfold parseIriReference at h
  cases hv : validateReference true (parse s) with
  | error e => simp [hv, Bind.bind, Except.bind] at h
  | ok _ =>
    simp only [hv, Bind.bind, Except.bind, Except.ok.injEq] at h
    subst h
    exact normalizeReference_idempotent hv

end Url.RFC3986
