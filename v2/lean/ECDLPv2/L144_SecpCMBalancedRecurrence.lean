import Mathlib
import ECDLPv2.L143_SecpCMKernelShiftRecurrence

/-!
# L144: balanced Eisenstein splitting for a direct division-polynomial recurrence

This module records the arithmetic split used to evaluate the off-axis index
  gamma = pi + omega.

For gamma = (A,B) with A = cmA and B = cmB+1, set
  q = ((A-1)/4, B/4),
  alpha = 2q,
  beta = gamma - 2q.
Then alpha+beta=gamma and alpha-beta=-1, a unit.  The exact degree
calculation shows that q, alpha and beta all have norm strictly below n.

The mathematical recurrence comes directly from Stange, Theorem 5.1, with
( alpha, beta ) = (2q, gamma-2q).  The 2-inertness of 2 in Z[omega] implies
that every nonzero CM endomorphism is unbiased.  If its norm is odd, its
geometric kernel has odd cardinality and nonidentity elements pair with their
inverses.  If its norm is even, both coordinates are even, so it factors
through [2] and its kernel contains E[2]; the three nonidentity 2-torsion
points sum to O, while all other kernel points pair with their inverses.
Thus the hat-factors in Theorem 5.1 are 1.  The chain rule (Theorem 3.3)
then gives

  Psi_(2q)(P) = Psi_2(q(P)) * Psi_q(P)^4 = -2*y(q(P))*Psi_q(P)^4,

and the target recurrence is

  Psi_gamma(P) = -4*y(q(P))^2 * Psi_q(P)^8 * Psi_beta(P)^2
                 * (x(beta(P))-x(alpha(P))).

The geometric identities above are research derivations from the cited
isogeny-polynomial theorems; this Lean module certifies the exact index and
norm arithmetic, not the function-theoretic recurrence itself.  No ECDLP
speedup is claimed until a complete evaluator and an information-bearing
ECDLP extraction step are established.
-/

namespace ECDLPv2.SecpCMBalancedRecurrence

open ECDLPv2.SecpCMFrobenius
open ECDLPv2.SecpCMZeroLattice
open ECDLPv2.SecpCMKernelShiftRecurrence
open ECDLPv2.SecpFrobeniusOddIsogeny

/-- Round one Eisenstein coordinate to the nearest multiple of four,
with a deterministic tie convention. -/
def quarterRound (z : ℤ) : ℤ := (z + 2) / 4

/-- The residual after rounding to a multiple of four. -/
def quarterResidual (z : ℤ) : ℤ := 4 * quarterRound z - z

theorem quarterResidual_formula (z : ℤ) :
    quarterResidual z = 2 - (z + 2) % 4 := by
  unfold quarterResidual quarterRound
  omega

theorem quarterResidual_bounds (z : ℤ) :
    -1 ≤ quarterResidual z ∧ quarterResidual z ≤ 2 := by
  rw [quarterResidual_formula]
  have h0 : 0 ≤ (z + 2) % 4 := by omega
  have h4 : (z + 2) % 4 < 4 := by omega
  omega

/-- Eisenstein norm is nonnegative. -/
theorem eisensteinNorm_nonneg (a b : ℤ) :
    0 ≤ eisensteinNorm a b := by
  have h : 4 * eisensteinNorm a b = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
    unfold eisensteinNorm
    ring
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

/-- The residual produced by coordinatewise quarter-rounding has bounded norm. -/
theorem quarterResidual_norm_le_seven (a b : ℤ) :
    eisensteinNorm (quarterResidual a) (quarterResidual b) ≤ 7 := by
  have ha := quarterResidual_bounds a
  have hb := quarterResidual_bounds b
  have hA : quarterResidual a = -1 ∨ quarterResidual a = 0 ∨
      quarterResidual a = 1 ∨ quarterResidual a = 2 := by omega
  have hB : quarterResidual b = -1 ∨ quarterResidual b = 0 ∨
      quarterResidual b = 1 ∨ quarterResidual b = 2 := by omega
  rcases hA with hA | hA | hA | hA
  all_goals rcases hB with hB | hB | hB | hB
  all_goals rw [hA, hB]
  all_goals norm_num [eisensteinNorm]

/-- The general balanced split: alpha=2q, beta=gamma-alpha,
    delta=alpha-beta=4q-gamma. -/
def splitQA (a : ℤ) : ℤ := quarterRound a
def splitQB (b : ℤ) : ℤ := quarterRound b
def splitBetaA (a : ℤ) : ℤ := a - 2 * splitQA a
def splitBetaB (b : ℤ) : ℤ := b - 2 * splitQB b
def splitDeltaA (a : ℤ) : ℤ := 4 * splitQA a - a
def splitDeltaB (b : ℤ) : ℤ := 4 * splitQB b - b

theorem balanced_split_coordinates (a b : ℤ) :
    (2 * splitQA a + splitBetaA a = a) ∧
    (2 * splitQB b + splitBetaB b = b) ∧
    (2 * splitQA a - splitBetaA a = splitDeltaA a) ∧
    (2 * splitQB b - splitBetaB b = splitDeltaB b) := by
  change
    (2 * quarterRound a + (a - 2 * quarterRound a) = a) ∧
    (2 * quarterRound b + (b - 2 * quarterRound b) = b) ∧
    (2 * quarterRound a - (a - 2 * quarterRound a) = 4 * quarterRound a - a) ∧
    (2 * quarterRound b - (b - 2 * quarterRound b) = 4 * quarterRound b - b)
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem eisensteinNorm_scale (c a b : ℤ) :
    eisensteinNorm (c * a) (c * b) = c ^ 2 * eisensteinNorm a b := by
  unfold eisensteinNorm
  ring

theorem balanced_split_q_norm_identity (a b : ℤ) :
    16 * eisensteinNorm (splitQA a) (splitQB b) =
      eisensteinNorm (a + splitDeltaA a) (b + splitDeltaB b) := by
  have ha : 4 * splitQA a = a + splitDeltaA a := by
    change 4 * quarterRound a = a + (4 * quarterRound a - a)
    ring
  have hb : 4 * splitQB b = b + splitDeltaB b := by
    change 4 * quarterRound b = b + (4 * quarterRound b - b)
    ring
  calc
    16 * eisensteinNorm (splitQA a) (splitQB b) =
        eisensteinNorm (4 * splitQA a) (4 * splitQB b) := by
          rw [eisensteinNorm_scale]
          norm_num
    _ = eisensteinNorm (a + splitDeltaA a) (b + splitDeltaB b) := by
          rw [ha, hb]

theorem balanced_split_beta_norm_identity (a b : ℤ) :
    4 * eisensteinNorm (splitBetaA a) (splitBetaB b) =
      eisensteinNorm (a - splitDeltaA a) (b - splitDeltaB b) := by
  have ha : 2 * splitBetaA a = a - splitDeltaA a := by
    simp [splitBetaA, splitDeltaA, splitQA, quarterRound, quarterResidual]
    ring
  have hb : 2 * splitBetaB b = b - splitDeltaB b := by
    simp [splitBetaB, splitDeltaB, splitQB, quarterRound, quarterResidual]
    ring
  calc
    4 * eisensteinNorm (splitBetaA a) (splitBetaB b) =
        eisensteinNorm (2 * splitBetaA a) (2 * splitBetaB b) := by
          rw [eisensteinNorm_scale]
          norm_num
    _ = eisensteinNorm (a - splitDeltaA a) (b - splitDeltaB b) := by
          rw [ha, hb]

/-- Target-specific quarter quotient, with gamma=pi+omega. -/
def targetQ_A : ℤ := quarterRound cmA
def targetQ_B : ℤ := quarterRound (cmB + 1)
def targetAlphaA : ℤ := 2 * targetQ_A
def targetAlphaB : ℤ := 2 * targetQ_B
def targetBetaA : ℤ := cmA - targetAlphaA
def targetBetaB : ℤ := cmB + 1 - targetAlphaB
def targetDeltaA : ℤ := targetAlphaA - targetBetaA
def targetDeltaB : ℤ := targetAlphaB - targetBetaB

theorem target_split_exact :
    targetQ_A = 91979353254113275055958955257284867062 ∧
    targetQ_B = 75853609866811635898812693916901439793 ∧
    targetAlphaA = 183958706508226550111917910514569734124 ∧
    targetAlphaB = 151707219733623271797625387833802879586 ∧
    targetBetaA = 183958706508226550111917910514569734125 ∧
    targetBetaB = 151707219733623271797625387833802879586 ∧
    targetDeltaA = -1 ∧ targetDeltaB = 0 := by
  norm_num [targetQ_A, targetQ_B, targetAlphaA, targetAlphaB,
    targetBetaA, targetBetaB, targetDeltaA, targetDeltaB,
    quarterRound, cmA, cmB]

theorem target_split_norms_exact :
    eisensteinNorm targetQ_A targetQ_B =
      7237005577332262213973186563042994240817279734062059023098239304489014596527 ∧
    eisensteinNorm targetAlphaA targetAlphaB =
      28948022309329048855892746252171976963269118936248236092392957217956058386108 ∧
    eisensteinNorm targetBetaA targetBetaB =
      28948022309329048855892746252171976963485329129531065920819167651151394974771 := by
  rcases target_split_exact with ⟨hqa, hqb, haa, hab, hba, hbb, hda, hdb⟩
  rw [hqa, hqb, haa, hab, hba, hbb]
  norm_num [eisensteinNorm]

theorem target_split_subindices_below_n :
    0 < eisensteinNorm targetQ_A targetQ_B ∧
    eisensteinNorm targetQ_A targetQ_B < secpN ∧
    0 < eisensteinNorm targetAlphaA targetAlphaB ∧
    eisensteinNorm targetAlphaA targetAlphaB < secpN ∧
    0 < eisensteinNorm targetBetaA targetBetaB ∧
    eisensteinNorm targetBetaA targetBetaB < secpN := by
  rcases target_split_norms_exact with ⟨hq, ha, hb⟩
  rw [hq, ha, hb]
  norm_num [secpN]

theorem target_split_action_nonzero :
    cmIndexAction targetQ_A targetQ_B ≠ 0 ∧
    cmIndexAction targetAlphaA targetAlphaB ≠ 0 ∧
    cmIndexAction targetBetaA targetBetaB ≠ 0 := by
  norm_num [cmIndexAction, targetQ_A, targetQ_B, targetAlphaA,
    targetAlphaB, targetBetaA, targetBetaB, quarterRound,
    secpGLVOmegaEigenvalue, secpN, cmA, cmB]

theorem target_split_delta_norm_eq_one :
    eisensteinNorm targetDeltaA targetDeltaB = 1 := by
  rcases target_split_exact with ⟨_, _, _, _, _, _, hda, hdb⟩
  rw [hda, hdb]
  norm_num [eisensteinNorm]

theorem target_split_delta_action_nonzero :
    cmIndexAction targetDeltaA targetDeltaB ≠ 0 := by
  rcases target_split_exact with ⟨_, _, _, _, _, _, hda, hdb⟩
  rw [hda, hdb]
  norm_num [cmIndexAction, secpN]

end ECDLPv2.SecpCMBalancedRecurrence
