import Mathlib
import ECDLPv2.L144_SecpCMBalancedRecurrence

/-!
# L145: quantitative contraction of the balanced Eisenstein split

For an index z=(a,b) in Z[omega], with N(a+b*omega)=a^2-a*b+b^2,
L144 defines q by rounding each coordinate to a multiple of four and sets

  alpha = 2*q, beta = z-alpha, delta = alpha-beta = 4*q-z.

The residual coordinates lie in {-1,0,1,2}, hence N(delta) <= 7.
The polarized Eisenstein norm satisfies

  N(u+v) <= 2*(N(u)+N(v)),

which yields the exact integer bounds

  8*N(q)    <= N(z)+7,
  2*N(beta) <= N(z)+7.

Consequently, whenever N(z)>7, both recursive children q and beta are
nonzero and have strictly smaller norm.  If delta=0, then z=4*q; this is
the exceptional branch to be handled by the [4] chain rule rather than the
relation-to-x recurrence.  This module proves the arithmetic contraction
and makes no claim that the full analytic evaluator is already formalized.
-/

namespace ECDLPv2.SecpCMNormContraction

open ECDLPv2.SecpCMBalancedRecurrence
open ECDLPv2.SecpCMFrobenius

/-- Polarization cross-term for the Eisenstein norm. -/
def eisensteinCross (a b c d : ℤ) : ℤ :=
  2 * a * c - a * d - b * c + 2 * b * d

/-- Exact polarization identity for N(z+w). -/
theorem eisensteinNorm_add_expansion (a b c d : ℤ) :
    eisensteinNorm (a + c) (b + d) =
      eisensteinNorm a b + eisensteinNorm c d + eisensteinCross a b c d := by
  unfold eisensteinNorm eisensteinCross
  ring

/-- The discriminant of the polarized form is a nonnegative square. -/
theorem eisensteinCross_discriminant (a b c d : ℤ) :
    4 * eisensteinNorm a b * eisensteinNorm c d -
        eisensteinCross a b c d ^ 2 =
      3 * (a * d - b * c) ^ 2 := by
  unfold eisensteinNorm eisensteinCross
  ring

/-- The cross-term is bounded above by the sum of the two norms. -/
theorem eisensteinCross_le_norm_sum (a b c d : ℤ) :
    eisensteinCross a b c d <= eisensteinNorm a b + eisensteinNorm c d := by
  have hdisc := eisensteinCross_discriminant a b c d
  have hA := eisensteinNorm_nonneg a b
  have hB := eisensteinNorm_nonneg c d
  have hprod :
      4 * eisensteinNorm a b * eisensteinNorm c d <=
        (eisensteinNorm a b + eisensteinNorm c d) ^ 2 := by
    nlinarith [sq_nonneg (eisensteinNorm a b - eisensteinNorm c d)]
  have hsq : eisensteinCross a b c d ^ 2 <=
      (eisensteinNorm a b + eisensteinNorm c d) ^ 2 := by
    nlinarith [hdisc, sq_nonneg (a * d - b * c), hprod]
  by_contra hnot
  have hlt : eisensteinNorm a b + eisensteinNorm c d <
      eisensteinCross a b c d := lt_of_not_ge hnot
  have hsum : 0 <= eisensteinNorm a b + eisensteinNorm c d := add_nonneg hA hB
  have hplus : 0 < eisensteinCross a b c d +
      (eisensteinNorm a b + eisensteinNorm c d) := by
    linarith
  have hprod : 0 <
      (eisensteinCross a b c d - (eisensteinNorm a b + eisensteinNorm c d)) *
      (eisensteinCross a b c d + (eisensteinNorm a b + eisensteinNorm c d)) :=
    mul_pos (sub_pos.mpr hlt) hplus
  nlinarith [hsq, hsum, hprod]

/-- Triangle-type upper bound for the Eisenstein norm. -/
theorem eisensteinNorm_add_le (a b c d : ℤ) :
    eisensteinNorm (a + c) (b + d) <=
      2 * (eisensteinNorm a b + eisensteinNorm c d) := by
  rw [eisensteinNorm_add_expansion]
  have h := eisensteinCross_le_norm_sum a b c d
  linarith

/-- The corresponding upper bound for subtraction. -/
theorem eisensteinNorm_sub_le (a b c d : ℤ) :
    eisensteinNorm (a - c) (b - d) <=
      2 * (eisensteinNorm a b + eisensteinNorm c d) := by
  have h := eisensteinNorm_add_le a b (-c) (-d)
  have hneg : eisensteinNorm (-c) (-d) = eisensteinNorm c d := by
    unfold eisensteinNorm
    ring
  simpa only [sub_eq_add_neg, hneg] using h

/-- The L144 rounding residual has Eisenstein norm at most seven. -/
theorem splitDelta_norm_le_seven (a b : ℤ) :
    eisensteinNorm (splitDeltaA a) (splitDeltaB b) <= 7 := by
  simpa [splitDeltaA, splitDeltaB, splitQA, splitQB, quarterResidual] using
    quarterResidual_norm_le_seven a b

/-- First child bound: eight times N(q) is at most N(z)+7. -/
theorem splitQ_eighth_bound (a b : ℤ) :
    8 * eisensteinNorm (splitQA a) (splitQB b) <= eisensteinNorm a b + 7 := by
  have hsplit := balanced_split_q_norm_identity a b
  have hadd := eisensteinNorm_add_le a b (splitDeltaA a) (splitDeltaB b)
  have hdelta := splitDelta_norm_le_seven a b
  nlinarith

/-- Second child bound: twice N(beta) is at most N(z)+7. -/
theorem splitBeta_half_bound (a b : ℤ) :
    2 * eisensteinNorm (splitBetaA a) (splitBetaB b) <= eisensteinNorm a b + 7 := by
  have hsplit := balanced_split_beta_norm_identity a b
  have hsub := eisensteinNorm_sub_le a b (splitDeltaA a) (splitDeltaB b)
  have hdelta := splitDelta_norm_le_seven a b
  nlinarith

/-- The Eisenstein norm vanishes exactly at the zero index. -/
theorem eisensteinNorm_eq_zero_iff (a b : ℤ) :
    eisensteinNorm a b = 0 <-> a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hform :
        4 * eisensteinNorm a b = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
      unfold eisensteinNorm
      ring
    rw [h] at hform
    have hb : b = 0 := by
      nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have ha : a = 0 := by
      rw [hb] at hform
      nlinarith [sq_nonneg a]
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [eisensteinNorm]

/-- If N(z)>7, the rounded q-child is nonzero. -/
theorem splitQ_norm_positive_of_parent_gt_seven (a b : ℤ)
    (hD : 7 < eisensteinNorm a b) :
    0 < eisensteinNorm (splitQA a) (splitQB b) := by
  have hnonneg := eisensteinNorm_nonneg (splitQA a) (splitQB b)
  by_contra hpos
  have hzero : eisensteinNorm (splitQA a) (splitQB b) = 0 := by omega
  obtain ⟨ha, hb⟩ := (eisensteinNorm_eq_zero_iff _ _).mp hzero
  have hda : splitDeltaA a = -a := by
    dsimp [splitDeltaA]
    rw [ha]
    ring
  have hdb : splitDeltaB b = -b := by
    dsimp [splitDeltaB]
    rw [hb]
    ring
  have hnorm :
      eisensteinNorm (splitDeltaA a) (splitDeltaB b) = eisensteinNorm a b := by
    rw [hda, hdb]
    unfold eisensteinNorm
    ring
  have hdelta := splitDelta_norm_le_seven a b
  omega

/-- If N(z)>7, the beta-child is nonzero. -/
theorem splitBeta_norm_positive_of_parent_gt_seven (a b : ℤ)
    (hD : 7 < eisensteinNorm a b) :
    0 < eisensteinNorm (splitBetaA a) (splitBetaB b) := by
  have hnonneg := eisensteinNorm_nonneg (splitBetaA a) (splitBetaB b)
  by_contra hpos
  have hzero : eisensteinNorm (splitBetaA a) (splitBetaB b) = 0 := by omega
  obtain ⟨ha, hb⟩ := (eisensteinNorm_eq_zero_iff _ _).mp hzero
  have ha' : a = 2 * splitQA a := by
    dsimp [splitBetaA] at ha
    linarith
  have hb' : b = 2 * splitQB b := by
    dsimp [splitBetaB] at hb
    linarith
  have hda : splitDeltaA a = a := by
    dsimp [splitDeltaA]
    linarith
  have hdb : splitDeltaB b = b := by
    dsimp [splitDeltaB]
    linarith
  have hnorm :
      eisensteinNorm (splitDeltaA a) (splitDeltaB b) = eisensteinNorm a b := by
    rw [hda, hdb]
  have hdelta := splitDelta_norm_le_seven a b
  omega

/-- Both recursive children are positive and strictly smaller once N(z)>7. -/
theorem balanced_split_children_contract (a b : ℤ)
    (hD : 7 < eisensteinNorm a b) :
    0 < eisensteinNorm (splitQA a) (splitQB b) /\
    eisensteinNorm (splitQA a) (splitQB b) < eisensteinNorm a b /\
    0 < eisensteinNorm (splitBetaA a) (splitBetaB b) /\
    eisensteinNorm (splitBetaA a) (splitBetaB b) < eisensteinNorm a b := by
  have hqpos := splitQ_norm_positive_of_parent_gt_seven a b hD
  have hbpos := splitBeta_norm_positive_of_parent_gt_seven a b hD
  have hqbound := splitQ_eighth_bound a b
  have hbbound := splitBeta_half_bound a b
  constructor
  · exact hqpos
  constructor
  · nlinarith
  constructor
  · exact hbpos
  · nlinarith

/-- A zero residual is exactly the exceptional 4-divisible split: z=4q. -/
theorem splitDelta_zero_gives_four_multiple (a b : ℤ)
    (hA : splitDeltaA a = 0) (hB : splitDeltaB b = 0) :
    a = 4 * splitQA a ∧ b = 4 * splitQB b := by
  constructor
  · dsimp [splitDeltaA] at hA
    linarith
  · dsimp [splitDeltaB] at hB
    linarith

/-- A nonzero residual is a nonzero isogeny index (positive Eisenstein norm). -/
theorem splitDelta_norm_positive_of_nonzero (a b : ℤ)
    (h : splitDeltaA a ≠ 0 ∨ splitDeltaB b ≠ 0) :
    0 < eisensteinNorm (splitDeltaA a) (splitDeltaB b) := by
  have hnonneg := eisensteinNorm_nonneg (splitDeltaA a) (splitDeltaB b)
  by_contra hpos
  have hzero : eisensteinNorm (splitDeltaA a) (splitDeltaB b) = 0 := by omega
  obtain ⟨ha, hb⟩ := (eisensteinNorm_eq_zero_iff _ _).mp hzero
  rcases h with hA | hB
  · exact hA ha
  · exact hB hb

end ECDLPv2.SecpCMNormContraction
