import ECDLPv2.L109_CountChallenge
import ECDLPv2.L134_CountOracleCore

/-!
# L147: concrete L109 count split and deterministic prefix-search bridge

This module does not change L109 or the abstract L134 core.  It identifies the
L109 input-prefix parameter with the abstract prefix count, proves the binary
split for every proper prefix of a full decomposition string, and instantiates
the greedy self-reduction on the actual L109 count.

It stops before decoding the returned bit string into factor-base labels and
before constructing the complete `Orc`/`hOrc`/`hcG` interface.
-/

namespace ECDLPv2.L147

/-- Replace the prefix field of an L109 instance, keeping the curve and target fixed. -/
def withPrefix (x : ECDLP109.Inst) (pref : List Bool) : ECDLP109.Inst :=
  match x with
  | (p, a, b, xR, yR, _) => (p, a, b, xR, yR, pref)

/-- The set of all full decomposition strings, before applying an input prefix. -/
def fullStrings (m : ℕ) (x : ECDLP109.Inst) : Set (List Bool) :=
  ECDLP109.strings m (withPrefix x [])

/-- The fixed length of every full L109 decomposition string. -/
noncomputable def stringLength (m : ℕ) (x : ECDLP109.Inst) : ℕ :=
  match x with
  | (p, _, _, _, _, _) =>
      m * (Nat.size (sInf {B : ℕ | p ≤ B ^ m}) + 1)

/-- The L109 prefix input is exactly filtering the full-string set by list prefix. -/
theorem strings_prefix_filter (m : ℕ) (x : ECDLP109.Inst) (pref : List Bool) :
    ECDLP109.strings m (withPrefix x pref) =
      {s | s ∈ fullStrings m x ∧ pref <+: s} := by
  rcases x with ⟨p, a, b, xR, yR, old⟩
  by_cases hp : p.Prime
  · ext s
    simp [fullStrings, withPrefix, ECDLP109.strings, hp]
    constructor
    · rintro ⟨hDisc, P, hStr, hPref, hPoints, hGeneric, hSum, hTarget⟩
      exact ⟨⟨hDisc, P, hStr, hPoints, hGeneric, hSum, hTarget⟩, hPref⟩
    · rintro ⟨⟨hDisc, P, hStr, hPoints, hGeneric, hSum, hTarget⟩, hPref⟩
      exact ⟨hDisc, P, hStr, hPref, hPoints, hGeneric, hSum, hTarget⟩
  · simp [fullStrings, withPrefix, ECDLP109.strings, hp]
/-- Every full decomposition string has the exact fixed L109 encoding length. -/
theorem fullStrings_length (m : ℕ) (x : ECDLP109.Inst) {s : List Bool}
    (hs : s ∈ fullStrings m x) : s.length = stringLength m x := by
  classical
  rcases x with ⟨p, a, b, xR, yR, old⟩
  change s ∈ ECDLP109.strings m (p, a, b, xR, yR, []) at hs
  simp only [ECDLP109.strings] at hs
  split_ifs at hs with hp
  · obtain ⟨_, P, hP, -⟩ := hs
    subst hP
    simp [stringLength, List.length_flatten, List.sum_ofFn]
  · exact absurd hs (by simp)

/-- `L134.StartsWith` is the same relation as `List.IsPrefix`. -/
theorem startsWith_iff_isPrefix (pref s : List Bool) :
    ECDLPv2.L134.StartsWith pref s ↔ pref <+: s := by
  change (∃ suffix, s = pref ++ suffix) ↔ pref <+: s
  exact (List.prefix_iff_exists_eq_append (l₁ := pref) (l₂ := s)).symm

/-- A proper prefix of a nonempty remaining suffix has exactly one next bit. -/
theorem prefix_split_next_bit (pref s : List Bool) (hShort : pref.length < s.length) :
    pref <+: s ↔
      (pref ++ [false] <+: s) ∨ (pref ++ [true] <+: s) := by
  constructor
  · intro h
    obtain ⟨tail, htail⟩ := List.prefix_iff_exists_append_eq.mp h
    cases tail with
    | nil =>
        have hEq : pref = s := by simpa using htail
        have hLen : pref.length = s.length := by simpa [hEq]
        omega
    | cons bit rest =>
        cases bit with
        | false =>
            apply Or.inl
            exact List.prefix_iff_exists_append_eq.mpr
              ⟨rest, by simpa [List.append_assoc] using htail⟩
        | true =>
            apply Or.inr
            exact List.prefix_iff_exists_append_eq.mpr
              ⟨rest, by simpa [List.append_assoc] using htail⟩
  · intro h
    rcases h with h | h
    · obtain ⟨tail, htail⟩ := List.prefix_iff_exists_append_eq.mp h
      exact List.prefix_iff_exists_append_eq.mpr
        ⟨false :: tail, by simpa [List.append_assoc] using htail⟩
    · obtain ⟨tail, htail⟩ := List.prefix_iff_exists_append_eq.mp h
      exact List.prefix_iff_exists_append_eq.mpr
        ⟨true :: tail, by simpa [List.append_assoc] using htail⟩

private theorem appendSingletonInjective
    {α : Type} (pref : List α) {a b : α}
    (h : pref ++ [a] = pref ++ [b]) : a = b := by
  induction pref with
  | nil =>
      simpa using h
  | cons head tail ih =>
      have h' : tail ++ [a] = tail ++ [b] := by
        injection h with hHead hTail
      exact ih h'

/-- A string cannot extend both different one-bit children of the same prefix. -/
theorem child_prefixes_disjoint (pref s : List Bool) :
    ¬ ((pref ++ [false] <+: s) ∧ (pref ++ [true] <+: s)) := by
  rintro ⟨hFalse, hTrue⟩
  have hFalse' := (List.prefix_iff_eq_take).mp hFalse
  have hTrue' := (List.prefix_iff_eq_take).mp hTrue
  have hLen : (pref ++ [false]).length = (pref ++ [true]).length := by simp
  have hEq : pref ++ [false] = pref ++ [true] := by
    calc
      pref ++ [false] = List.take (pref ++ [false]).length s := hFalse'
      _ = List.take (pref ++ [true]).length s := by rw [hLen]
      _ = pref ++ [true] := hTrue'.symm
  have hTail : false = true := appendSingletonInjective pref hEq
  cases hTail

/-- The actual L109 prefix-filtered set splits into its two disjoint children. -/
theorem strings_split (m : ℕ) (x : ECDLP109.Inst) (pref : List Bool)
    (hDepth : pref.length < stringLength m x) :
    ECDLP109.strings m (withPrefix x pref) =
      ECDLP109.strings m (withPrefix x (pref ++ [false])) ∪
      ECDLP109.strings m (withPrefix x (pref ++ [true])) := by
  rw [strings_prefix_filter, strings_prefix_filter, strings_prefix_filter]
  ext s
  simp only [Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨hs, hpref⟩
    have hShort : pref.length < s.length := by
      rw [fullStrings_length m x hs]
      exact hDepth
    rcases (prefix_split_next_bit pref s hShort).mp hpref with h | h
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr ⟨hs, h⟩
  · rintro (⟨hs, hFalse⟩ | ⟨hs, hTrue⟩)
    · have hShort : pref.length < s.length := by
        rw [fullStrings_length m x hs]
        exact hDepth
      exact ⟨hs,
        (prefix_split_next_bit pref s hShort).mpr (Or.inl hFalse)⟩
    · have hShort : pref.length < s.length := by
        rw [fullStrings_length m x hs]
        exact hDepth
      exact ⟨hs,
        (prefix_split_next_bit pref s hShort).mpr (Or.inr hTrue)⟩

/-- The two child string sets are disjoint. -/
theorem child_strings_disjoint (m : ℕ) (x : ECDLP109.Inst) (pref : List Bool) :
    Disjoint
      (ECDLP109.strings m (withPrefix x (pref ++ [false])))
      (ECDLP109.strings m (withPrefix x (pref ++ [true]))) := by
  rw [strings_prefix_filter, strings_prefix_filter]
  apply Set.disjoint_left.mpr
  intro s hFalse hTrue
  exact child_prefixes_disjoint pref s ⟨hFalse.2, hTrue.2⟩

/-- The concrete L109 count obeys the binary split at every proper prefix. -/
theorem count_split (m : ℕ) (x : ECDLP109.Inst) (pref : List Bool)
    (hDepth : pref.length < stringLength m x) :
    ECDLP109.count m (withPrefix x pref) =
      ECDLP109.count m (withPrefix x (pref ++ [false])) +
      ECDLP109.count m (withPrefix x (pref ++ [true])) := by
  unfold ECDLP109.count
  rw [strings_split m x pref hDepth]
  exact Set.ncard_union_eq (child_strings_disjoint m x pref)
    (ECDLP109.strings_finite m (withPrefix x (pref ++ [false])))
    (ECDLP109.strings_finite m (withPrefix x (pref ++ [true])))

/-- The finite full-string family used by the abstract L134 greedy search. -/
noncomputable def fullFinset (m : ℕ) (x : ECDLP109.Inst) : Finset (List Bool) :=
  (ECDLP109.strings_finite m (withPrefix x [])).toFinset

@[simp] theorem mem_fullFinset (m : ℕ) (x : ECDLP109.Inst) (s : List Bool) :
    s ∈ fullFinset m x ↔ s ∈ fullStrings m x := by
  simp [fullFinset, fullStrings]

/-- The abstract L134 prefix count equals the concrete L109 count. -/
theorem prefixCount_eq_count (m : ℕ) (x : ECDLP109.Inst) (pref : List Bool) :
    ECDLPv2.L134.prefixCount (fullFinset m x) pref =
      ECDLP109.count m (withPrefix x pref) := by
  classical
  unfold ECDLPv2.L134.prefixCount ECDLP109.count
  have hFilter :
      (fullFinset m x).filter (fun s => ECDLPv2.L134.StartsWith pref s) =
        (ECDLP109.strings_finite m (withPrefix x pref)).toFinset := by
    ext s
    simp [fullFinset, strings_prefix_filter, startsWith_iff_isPrefix]
  rw [hFilter]
  exact (Set.ncard_eq_toFinset_card _
    (ECDLP109.strings_finite m (withPrefix x pref))).symm

/-- The prefix-count split required by L134 is now proved for the actual L109 count. -/
theorem prefixCount_split (m : ℕ) (x : ECDLP109.Inst) (pref : List Bool)
    (hDepth : pref.length < stringLength m x) :
    ECDLPv2.L134.prefixCount (fullFinset m x) pref =
      ECDLPv2.L134.prefixCount (fullFinset m x) (pref ++ [false]) +
      ECDLPv2.L134.prefixCount (fullFinset m x) (pref ++ [true]) := by
  rw [prefixCount_eq_count m x pref,
      prefixCount_eq_count m x (pref ++ [false]),
      prefixCount_eq_count m x (pref ++ [true])]
  exact count_split m x pref hDepth

/--
If the initial L109 count is positive, greedy prefix search returns an actual
full decomposition string from `ECDLP109.strings` with empty prefix.
-/
theorem greedy_count_returns_member (m : ℕ) (x : ECDLP109.Inst)
    (hStart : 0 < ECDLP109.count m (withPrefix x [])) :
    ECDLPv2.L134.greedyPrefix
      (fun pref => ECDLP109.count m (withPrefix x pref)) (stringLength m x) ∈
        fullFinset m x := by
  apply ECDLPv2.L134.greedyPrefix_mem (fullFinset m x) (stringLength m x)
  · intro s hs
    exact fullStrings_length m x ((mem_fullFinset m x s).mp hs)
  · intro pref
    exact (prefixCount_eq_count m x pref).symm
  · intro pref hDepth
    exact count_split m x pref hDepth
  · simpa [withPrefix] using hStart

#print axioms ECDLPv2.L147.count_split
#print axioms ECDLPv2.L147.prefixCount_eq_count
#print axioms ECDLPv2.L147.greedy_count_returns_member

end ECDLPv2.L147
