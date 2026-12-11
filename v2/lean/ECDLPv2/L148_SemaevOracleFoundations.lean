import ECDLPv2.L147_SemaevPrefixCountBridge
import ECDLP.L46_Oracle
import ECDLP.L46_Bridge
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# L148: bridge positive L109 counts to labelled factor-base decompositions.

A positive L109 count yields a full string by L147.  This module unpacks the
actual L109 witness and feeds its point and genericity conditions directly to
L46's `cond_iff`; it deliberately avoids the older aggregate
`strings_nonempty_iff` bridge, whose transitive axiom audit was not clean in
Run #25.  Conversely, `cond_iff` turns a `Dec` witness back into a valid L109
string.  A finite enumeration of admissible affine points then turns the
decomposition into the `Fin 5 -> Fin f` labels expected by L119.

The separate `L132_Final.countingRate_all` theorem was compiled and its axiom
list was checked in Run #25.  Its import is intentionally kept out of this
module so that ordinary L148 proof iterations do not rebuild its large
computability/factoring dependency graph.

IMPORTANT: `logicalOracle` below is deliberately marked noncomputable.  It
proves the exact `hOrc`-shaped soundness interface, but uses classical choice
rather than an executable bit-string decoder.  It is not yet the claimed
algorithmic oracle.  Replacing this choice by an efficient decoder is the
next concrete obligation.
-/

namespace ECDLPv2.L148

/-- Computable ceiling of the fifth root: the least `B` with `p ≤ B ^ 5`.
The `p = 0` case is separated because the empty predecessor would otherwise
make the formula return one. `Nat.nthRoot` uses the executable Newton method. -/
def boxBound (p : ℕ) : ℕ :=
  if p = 0 then 0 else Nat.nthRoot 5 (p - 1) + 1

/-- The executable bound is the least natural number whose fifth power
covers `p`. This specification is also used to identify it with L109's
mathematical `sInf` bound. -/
theorem boxBound_spec (p : ℕ) :
    p ≤ boxBound p ^ 5 ∧ ∀ B : ℕ, p ≤ B ^ 5 → boxBound p ≤ B := by
  by_cases hp : p = 0
  · subst p
    simp [boxBound]
  · have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    have hpow : p - 1 < (Nat.nthRoot 5 (p - 1) + 1) ^ 5 :=
      Nat.lt_pow_nthRoot_add_one (by decide : 5 ≠ 0) (p - 1)
    refine ⟨?_, ?_⟩
    · change p ≤ (if p = 0 then 0 else Nat.nthRoot 5 (p - 1) + 1) ^ 5
      simp [hp]
      omega
    · intro B hB
      have hlt : p - 1 < B ^ 5 := by omega
      have hroot : Nat.nthRoot 5 (p - 1) < B :=
        (Nat.nthRoot_lt_iff (by decide : 5 ≠ 0)).2 hlt
      change (if p = 0 then 0 else Nat.nthRoot 5 (p - 1) + 1) ≤ B
      simp [hp]
      omega

/-- Exact compatibility with the historical L109 `sInf` expression. -/
theorem boxBound_eq_sInf (p : ℕ) :
    boxBound p = sInf {B : ℕ | p ≤ B ^ 5} := by
  have hnonempty : {B : ℕ | p ≤ B ^ 5}.Nonempty :=
    ⟨boxBound p, (boxBound_spec p).1⟩
  apply Nat.le_antisymm
  · exact (boxBound_spec p).2 _ (Nat.sInf_mem hnonempty)
  · exact Nat.sInf_le (boxBound_spec p).1

end ECDLPv2.L148

namespace ECDLPv2.L148

open WeierstrassCurve WeierstrassCurve.Affine

/-- Computational x-coordinate of an affine Weierstrass point.
This adapter needs only the curve's commutative-ring structure, not a field. -/
def affineX {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W.toAffine.Point → R
  | .zero => 0
  | .some x _ _ => x

end ECDLPv2.L148

noncomputable section

namespace ECDLPv2.L148

open WeierstrassCurve WeierstrassCurve.Affine

variable {p : ℕ} [Fact p.Prime]

/-- Use ZMod's canonical ring structure. Mathlib makes this definitionally
    equal to the CommRing parent of its prime-field instance. -/
local instance instL148ZModCommRing : CommRing (ZMod p) :=
  ZMod.commRing p

/-- Transparent alias of the literal short curve used by L109.
Keep the modulus as an explicit argument: it cannot be inferred from `a` and `b`,
and leaving it implicit creates unresolved `Fact (Nat.Prime ?p)` metavariables
in declarations whose result type no longer mentions the modulus. -/
abbrev shortCurve (p a b : ℕ) [Fact p.Prime] : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, (a : ZMod p), (b : ZMod p)⟩


/-- L109 input for a nonzero target, using its canonical coordinate residues. -/
def targetInst (a b : ℕ) (R : (shortCurve p a b).toAffine.Point) : ECDLP109.Inst :=
  let q := ECDLP.L30.coord (shortCurve p a b).toAffine R
  (p, a, b, q.1.val, q.2.val, [])

/-- L109 is definitionally the legacy L35 string language; retain this
identity as a regression check for the copied encoding. -/
theorem strings_eq_legacy (m : ℕ) (x : ECDLP109.Inst) :
    ECDLP109.strings m x = ECDLP.strings m x := by
  rfl

/-- A positive count is not merely a numerical fact: L147 produces a full
bit string belonging to the actual L109 decomposition language. -/
theorem count_positive_to_Dec (a b : ℕ)
    (R : (shortCurve p a b).toAffine.Point) (hR : R ≠ 0)
    (hCount : 0 < ECDLP109.count 5 (targetInst (p := p) a b R)) :
    ∃ P : Fin 5 → (shortCurve p a b).toAffine.Point,
      P ∈ ECDLP.L46.Dec (shortCurve p a b).toAffine
        (fun x : ZMod p => x.val < boxBound p) 4 R := by
  let x := targetInst (p := p) a b R
  have hStart : 0 < ECDLP109.count 5 (ECDLPv2.L147.withPrefix x []) := by
    simpa [x, targetInst, ECDLPv2.L147.withPrefix] using hCount
  let s : List Bool := ECDLPv2.L134.greedyPrefix
    (fun pref => ECDLP109.count 5 (ECDLPv2.L147.withPrefix x pref))
    (ECDLPv2.L147.stringLength 5 x)
  have hMem : s ∈ ECDLPv2.L147.fullFinset 5 x := by
    exact ECDLPv2.L147.greedy_count_returns_member 5 x hStart
  have hs0 : s ∈ ECDLPv2.L147.fullStrings 5 x :=
    (ECDLPv2.L147.mem_fullFinset 5 x s).mp hMem
  have hs : s ∈ ECDLP109.strings 5 (targetInst (p := p) a b R) := by
    simpa [x, targetInst, ECDLPv2.L147.fullStrings,
      ECDLPv2.L147.withPrefix] using hs0
  simp only [targetInst] at hs
  -- The file-local instance above makes the CommRing parameter of every
  -- affine point agree definitionally with the one selected by L109.
  let q := ECDLP.L30.coord ((shortCurve p a b).toAffine) R
  simp only [ECDLP109.strings] at hs
  split_ifs at hs with hPrime
  · obtain ⟨_hDisc, P, _hCode, _hPrefix, hPoints, hGeneric, hSum, hTarget⟩ := hs
    have hPoints' : ∀ i, P i ≠ 0 ∧
        (ECDLP.L30.coord ((shortCurve p a b).toAffine) (P i)).1.val < boxBound p := by
      intro i
      obtain ⟨hne, hx⟩ := hPoints i
      refine ⟨hne, ?_⟩
      simpa only [boxBound_eq_sInf] using hx
    have hGeneric' : ∀ k : Fin 5, 0 < k.val →
        ((List.ofFn P).take k).sum ≠ 0 ∧
        (ECDLP.L30.coord ((shortCurve p a b).toAffine)
          (((List.ofFn P).take k).sum)).1 ≠
          (ECDLP.L30.coord ((shortCurve p a b).toAffine) (P k)).1 := by
      intro k hk
      obtain ⟨hS, hx⟩ := hGeneric k hk
      refine ⟨hS, ?_⟩
      exact hx
    have hTarget' :
        ECDLP.L30.coord ((shortCurve p a b).toAffine) ((List.ofFn P).sum) =
          (q.1, q.2) := by
      simpa [q] using hTarget
    have hData := (ECDLP.L46.cond_iff
        ((shortCurve p a b).toAffine) (boxBound p) q.1 q.2 P).1
      ⟨hPoints', hGeneric', hSum, hTarget'⟩
    rcases hData with ⟨Q, hQ, hQcoord, hPDec⟩
    have hQR : Q = R :=
      ECDLP.L46.coord_inj (W := (shortCurve p a b).toAffine)
        hQ hR (by simpa [q] using hQcoord)
    subst Q
    exact ⟨P, hPDec⟩
  · exact absurd hs (by simp)


/-- Conversely, every `Dec` witness on a nonsingular curve gives a nonempty
L109 string set, hence a positive count.  The discriminant hypothesis is
essential: L109 deliberately assigns the empty language to singular models. -/
theorem dec_witness_to_count_positive (a b : ℕ)
    (R : (shortCurve p a b).toAffine.Point) (hR : R ≠ 0)
    (hDisc : (shortCurve p a b).Δ ≠ 0)
    (P : Fin 5 → (shortCurve p a b).toAffine.Point)
    (hDec : P ∈ ECDLP.L46.Dec (shortCurve p a b).toAffine
      (fun x : ZMod p => x.val < boxBound p) 4 R) :
    0 < ECDLP109.count 5 (targetInst (p := p) a b R) := by
  -- Keep the point carrier identical to shortCurve's carrier; do not synthesize
  -- a second affine carrier from the bare type `ZMod p`.
  let q := ECDLP.L30.coord ((shortCurve p a b).toAffine) R
  let inst : ECDLP109.Inst := (p, a, b, q.1.val, q.2.val, [])
  have hCond := (ECDLP.L46.cond_iff
      ((shortCurve p a b).toAffine) (boxBound p) q.1 q.2 P).2
    ⟨R, hR, rfl, hDec⟩
  let s : List Bool :=
    ECDLP109.encodeDecomposition ((shortCurve p a b).toAffine) 5 (boxBound p) P
  have hs : s ∈ ECDLP109.strings 5 inst := by
    have hp : p.Prime := Fact.out
    change s ∈ ECDLP109.strings 5 (p, a, b, q.1.val, q.2.val, [])
    simp only [ECDLP109.strings, dif_pos hp, Set.mem_setOf_eq]
    refine ⟨hDisc, P, ?_, List.nil_prefix, ?_, ?_, hCond.2.2.1, ?_⟩
    · change ECDLP109.encodeDecomposition
          ((shortCurve p a b).toAffine) 5 (sInf {B | p ≤ B ^ 5}) P =
        ECDLP109.encodeDecomposition
          ((shortCurve p a b).toAffine) 5 (boxBound p) P
      rw [boxBound_eq_sInf p]
    · intro i
      refine ⟨(hCond.1 i).1, ?_⟩
      have hx := (hCond.1 i).2
      simpa only [boxBound_eq_sInf] using hx
    · intro k hk
      obtain ⟨hS, hx⟩ := hCond.2.1 k hk
      refine ⟨hS, ?_⟩
      exact hx
    · simpa [q] using hCond.2.2.2
  have hNew : (ECDLP109.strings 5 inst).Nonempty := ⟨s, hs⟩
  have hCountNe : ECDLP109.count 5 inst ≠ 0 := by
    intro hZero
    have hEmpty := (ECDLP109.count_eq_zero_iff 5 inst).mp hZero
    rcases hNew with ⟨t, ht⟩
    rw [hEmpty] at ht
    exact Set.notMem_empty t ht
  change 0 < ECDLP109.count 5 inst
  exact Nat.pos_of_ne_zero hCountNe


/-- The admissible point set of the five-factor factor base.  It includes
x=0, matching L109 exactly; no positivity filter is applied. -/
abbrev FactorPoint (a b : ℕ) :=
  {P : (shortCurve p a b).toAffine.Point //
    P ≠ 0 ∧ (ECDLPv2.L148.affineX (shortCurve p a b) P).val < boxBound p}

/-- The subtype is finite because the ambient affine curve is finite; the
predicate's decision procedure is supplied classically. -/
noncomputable instance factorPointFintype (a b : ℕ) :
    Fintype (FactorPoint (p := p) a b) := by
  classical
  infer_instance

/-- A finite indexing of the exact factor-base point set. -/
noncomputable def factorPointEquiv (a b : ℕ) :
    FactorPoint (p := p) a b ≃
      Fin (Fintype.card (FactorPoint (p := p) a b)) :=
  Fintype.equivFin _

/-- Point represented by a factor-base label. -/
noncomputable def factorPointLabel (a b : ℕ)
    (i : Fin (Fintype.card (FactorPoint (p := p) a b))) :
    (shortCurve p a b).toAffine.Point :=
  ((factorPointEquiv (p := p) a b).symm i).val

/-- Label of a point known to be in the factor base. -/
noncomputable def factorPointIndex (a b : ℕ)
    (P : (shortCurve p a b).toAffine.Point)
    (hP : P ≠ 0 ∧
      (ECDLPv2.L148.affineX (shortCurve p a b) P).val < boxBound p) :
    Fin (Fintype.card (FactorPoint (p := p) a b)) :=
  factorPointEquiv (p := p) a b ⟨P, hP⟩

theorem factorPointLabel_index (a b : ℕ)
    (P : (shortCurve p a b).toAffine.Point)
    (hP : P ≠ 0 ∧
      (ECDLPv2.L148.affineX (shortCurve p a b) P).val < boxBound p) :
    factorPointLabel (p := p) a b (factorPointIndex (p := p) a b P hP) = P := by
  simp [factorPointLabel, factorPointIndex]

/-- Every `Dec` witness can be converted to the finite index tuple expected
by L119, while preserving the represented group sum. -/
theorem dec_to_factor_labels (a b : ℕ)
    (R : (shortCurve p a b).toAffine.Point)
    (P : Fin 5 → (shortCurve p a b).toAffine.Point)
    (hDec : P ∈ ECDLP.L46.Dec (shortCurve p a b).toAffine
      (fun x : ZMod p => x.val < boxBound p) 4 R) :
    ∃ t : Fin 5 → Fin (Fintype.card (FactorPoint (p := p) a b)),
      ∑ j, factorPointLabel (p := p) a b (t j) = R := by
  have hmem := (ECDLP.L46.mem_Dec (W := (shortCurve p a b).toAffine)
    (fun x : ZMod p => x.val < boxBound p) 4 R P).mp hDec
  have hbase (i : Fin 5) :
      P i ≠ 0 ∧
        (ECDLPv2.L148.affineX (shortCurve p a b) (P i)).val < boxBound p := by
    have hi := hmem.1 i
    have hx : ECDLPv2.L148.affineX (shortCurve p a b) (P i) =
        ECDLP.L43.xco (shortCurve p a b).toAffine (P i) := by
      cases P i <;> rfl
    exact ⟨hi.1, by rw [hx]; exact hi.2⟩
  let t : Fin 5 → Fin (Fintype.card (FactorPoint (p := p) a b)) :=
    fun i => factorPointIndex (p := p) a b (P i) (hbase i)
  refine ⟨t, ?_⟩
  calc
    ∑ j, factorPointLabel (p := p) a b (t j) = ∑ j, P j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact factorPointLabel_index (p := p) a b (P j) (hbase j)
    _ = R := hmem.2.2

/-- Classical witness choice packages the mathematical oracle answer.  It is
not an executable decoder yet. -/
noncomputable def chosenFactorTuple (a b : ℕ)
    (R : (shortCurve p a b).toAffine.Point) (hR : R ≠ 0)
    (hCount : 0 < ECDLP109.count 5 (targetInst (p := p) a b R)) :
    Fin 5 → Fin (Fintype.card (FactorPoint (p := p) a b)) := by
  classical
  let hDec := count_positive_to_Dec (p := p) a b R hR hCount
  let P := Classical.choose hDec
  have hP : P ∈ ECDLP.L46.Dec (shortCurve p a b).toAffine
      (fun x : ZMod p => x.val < boxBound p) 4 R := Classical.choose_spec hDec
  exact Classical.choose (dec_to_factor_labels (p := p) a b R P hP)

theorem chosenFactorTuple_sound (a b : ℕ)
    (R : (shortCurve p a b).toAffine.Point) (hR : R ≠ 0)
    (hCount : 0 < ECDLP109.count 5 (targetInst (p := p) a b R)) :
    ∑ j, factorPointLabel (p := p) a b
      (chosenFactorTuple (p := p) a b R hR hCount j) = R := by
  classical
  unfold chosenFactorTuple
  let hDec := count_positive_to_Dec (p := p) a b R hR hCount
  let P := Classical.choose hDec
  have hP : P ∈ ECDLP.L46.Dec (shortCurve p a b).toAffine
      (fun x : ZMod p => x.val < boxBound p) 4 R := Classical.choose_spec hDec
  exact Classical.choose_spec (dec_to_factor_labels (p := p) a b R P hP)

/-- The history-independent, logically sound oracle with the exact L119
output type.  Its noncomputability is explicit and must not be confused with
an implementation of the decoding procedure. -/
abbrev OracleValue (a b : ℕ) :=
  Option (Fin 5 → Fin (Fintype.card (FactorPoint (p := p) a b)))

noncomputable def logicalOracle (a b : ℕ)
    (h : List (OracleValue (p := p) a b))
    (R : (shortCurve p a b).toAffine.Point) : OracleValue (p := p) a b := by
  classical
  exact if hR : R ≠ 0 then
    if hCount : 0 < ECDLP109.count 5 (targetInst (p := p) a b R) then
      some (chosenFactorTuple (p := p) a b R hR hCount)
    else none
  else none

theorem logicalOracle_hOrc (a b : ℕ)
    (h : List (OracleValue (p := p) a b))
    (R : (shortCurve p a b).toAffine.Point)
    (t : Fin 5 → Fin (Fintype.card (FactorPoint (p := p) a b)))
    (hAnswer : logicalOracle (p := p) a b h R = some t) :
    ∑ j, factorPointLabel (p := p) a b (t j) = R := by
  by_cases hR : R ≠ 0
  · by_cases hCount : 0 < ECDLP109.count 5 (targetInst (p := p) a b R)
    · simp [logicalOracle, hR, hCount] at hAnswer
      subst t
      exact chosenFactorTuple_sound (p := p) a b R hR hCount
    · simp [logicalOracle, hR, hCount] at hAnswer
  · simp [logicalOracle, hR] at hAnswer

/-- On a nonsingular model, the logical oracle accepts exactly the nonzero
targets with a generic factor-base decomposition.  This is the completeness
bridge needed to turn the L49 coverage estimate into L116's `hcG`. -/
theorem logicalOracle_accept_iff (a b : ℕ)
    (hDisc : (shortCurve p a b).Δ ≠ 0)
    (h : List (OracleValue (p := p) a b))
    (R : (shortCurve p a b).toAffine.Point) :
    (logicalOracle (p := p) a b h R).isSome = true ↔
      R ≠ 0 ∧ ∃ P : Fin 5 → (shortCurve p a b).toAffine.Point,
        P ∈ ECDLP.L46.Dec (shortCurve p a b).toAffine
          (fun x : ZMod p => x.val < boxBound p) 4 R := by
  by_cases hR : R ≠ 0
  · by_cases hCount : 0 < ECDLP109.count 5 (targetInst (p := p) a b R)
    · have hDec := count_positive_to_Dec (p := p) a b R hR hCount
      constructor
      · intro _
        exact ⟨hR, hDec⟩
      · intro _
        simp [logicalOracle, hR, hCount]
    · have hNoDec : ¬ ∃ P : Fin 5 → (shortCurve p a b).toAffine.Point,
          P ∈ ECDLP.L46.Dec (shortCurve p a b).toAffine
            (fun x : ZMod p => x.val < boxBound p) 4 R := by
        rintro ⟨P, hP⟩
        exact hCount (dec_witness_to_count_positive (p := p) a b R hR hDisc P hP)
      constructor
      · simp [logicalOracle, hR, hCount]
      · rintro ⟨_, hP⟩
        exact (hNoDec hP).elim
  · simp [logicalOracle, hR]

/-- Conditional `hcG` interface: once a fixed-model coverage argument gives a
lower bound for the number of nonzero targets in `Dec`, the history-independent
logical oracle has exactly the same accepted set for every history.  This
isolates the remaining coverage arithmetic from the count/decoder bridge. -/
theorem logicalOracle_hcG (a b : ℕ)
    (hDisc : (shortCurve p a b).Δ ≠ 0) (c : ℝ)
    (hCoverage : c * (Fintype.card (shortCurve p a b).toAffine.Point : ℝ) ≤
      ((Finset.univ.filter (fun R : (shortCurve p a b).toAffine.Point =>
        R ≠ 0 ∧ ∃ P : Fin 5 → (shortCurve p a b).toAffine.Point,
          P ∈ ECDLP.L46.Dec (shortCurve p a b).toAffine
            (fun x : ZMod p => x.val < boxBound p) 4 R)).card : ℝ)) :
    ∀ h : List (OracleValue (p := p) a b),
      c * (Fintype.card (shortCurve p a b).toAffine.Point : ℝ) ≤
        ((Finset.univ.filter (fun R : (shortCurve p a b).toAffine.Point =>
          (logicalOracle (p := p) a b h R).isSome = true)).card : ℝ) := by
  classical
  intro h
  have hSet :
      Finset.univ.filter (fun R : (shortCurve p a b).toAffine.Point =>
        (logicalOracle (p := p) a b h R).isSome = true) =
      Finset.univ.filter (fun R : (shortCurve p a b).toAffine.Point =>
        R ≠ 0 ∧ ∃ P : Fin 5 → (shortCurve p a b).toAffine.Point,
          P ∈ ECDLP.L46.Dec (shortCurve p a b).toAffine
            (fun x : ZMod p => x.val < boxBound p) 4 R) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact logicalOracle_accept_iff (p := p) a b hDisc h R
  rw [hSet]
  exact hCoverage

end ECDLPv2.L148

#print axioms ECDLPv2.L148.count_positive_to_Dec
#print axioms ECDLPv2.L148.dec_to_factor_labels
#print axioms ECDLPv2.L148.logicalOracle_hOrc
#print axioms ECDLPv2.L148.strings_eq_legacy
#print axioms ECDLP.L46.cond_iff
#print axioms ECDLP.L46.mem_Dec
#print axioms ECDLPv2.L148.dec_witness_to_count_positive
#print axioms ECDLPv2.L148.logicalOracle_accept_iff
#print axioms ECDLPv2.L148.logicalOracle_hcG
