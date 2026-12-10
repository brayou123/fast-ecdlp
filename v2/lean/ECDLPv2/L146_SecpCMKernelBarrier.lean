import Mathlib
import ECDLPv2.L145_SecpCMNormContraction

/-!
# L146: the CM norm barrier for the rational secp256k1 subgroup

The scalar specialization of an Eisenstein index (a,b) is
  a + b*mu modulo n,
where mu^2+mu+1 = 0 modulo n.  Its product with the conjugate scalar
  a + b*mu^2
is congruent modulo n to the Eisenstein norm a^2-a*b+b^2.
Therefore, if the scalar action is zero, n divides the Eisenstein norm.
In particular, every index with norm strictly between 0 and n acts
nontrivially on the prime-order rational subgroup.

Combined with L145, this proves that every nonzero recursive child of a
node whose norm lies in (7,n) is nonzero on the target point.  A nonzero
rounding residual has norm at most seven, and hence also acts nontrivially.
The zero-residual branch remains the explicit [4]-chain-rule case.

This closes the arithmetic nonvanishing gate for the balanced recurrence.
It does not formalize Stange's function identity or provide a complete
division-polynomial evaluator, and it does not extract a discrete logarithm.
-/

namespace ECDLPv2.SecpCMKernelBarrier

open ECDLPv2.SecpCMFrobenius
open ECDLPv2.SecpCMZeroLattice
open ECDLPv2.SecpFrobeniusOddIsogeny
open ECDLPv2.SecpCMBalancedRecurrence
open ECDLPv2.SecpCMNormContraction

/-- The chosen Eisenstein eigenvalue is a cube root of unity modulo n. -/
theorem omega_eigenvalue_cubic_residue :
    (secpGLVOmegaEigenvalue ^ 2 + secpGLVOmegaEigenvalue + 1) % secpN = 0 := by
  norm_num [secpGLVOmegaEigenvalue, secpN]

/-- If an index acts as zero, its Eisenstein norm is divisible by n. -/
theorem scalar_action_zero_implies_norm_divisible (a b : ℤ)
    (hzero : cmIndexAction a b = 0) :
    secpN ∣ eisensteinNorm a b := by
  let μ : ℤ := secpGLVOmegaEigenvalue
  have hmu1 : secpN ∣ μ ^ 2 + μ + 1 := by
    apply Int.dvd_of_emod_eq_zero
    dsimp [μ]
    exact omega_eigenvalue_cubic_residue
  rcases hmu1 with ⟨k, hk⟩
  have hmu2 : secpN ∣ μ ^ 3 - 1 := by
    refine ⟨(μ - 1) * k, ?_⟩
    calc
      μ ^ 3 - 1 = (μ - 1) * (μ ^ 2 + μ + 1) := by ring
      _ = (μ - 1) * (secpN * k) := by rw [hk]
      _ = secpN * ((μ - 1) * k) := by ring
  rcases hmu2 with ⟨j, hj⟩
  have hscalar : secpN ∣ a + b * μ := by
    apply Int.dvd_of_emod_eq_zero
    simpa [cmIndexAction, μ] using hzero
  rcases hscalar with ⟨r, hr⟩
  have hproduct :
      secpN ∣ (a + b * μ) * (a + b * μ ^ 2) := by
    refine ⟨r * (a + b * μ ^ 2), ?_⟩
    rw [hr]
    ring
  have hfactor :
      (a + b * μ) * (a + b * μ ^ 2) - eisensteinNorm a b =
        a * b * (μ ^ 2 + μ + 1) + b ^ 2 * (μ ^ 3 - 1) := by
    unfold eisensteinNorm
    ring
  have hdifference :
      secpN ∣ (a + b * μ) * (a + b * μ ^ 2) - eisensteinNorm a b := by
    refine ⟨a * b * k + b ^ 2 * j, ?_⟩
    rw [hfactor, hk, hj]
    ring
  rcases hproduct with ⟨r', hr'⟩
  rcases hdifference with ⟨s', hs'⟩
  refine ⟨r' - s', ?_⟩
  calc
    eisensteinNorm a b =
        (a + b * μ) * (a + b * μ ^ 2) -
          ((a + b * μ) * (a + b * μ ^ 2) - eisensteinNorm a b) := by ring
    _ = secpN * r' - secpN * s' := by
      calc
        (a + b * μ) * (a + b * μ ^ 2) -
            ((a + b * μ) * (a + b * μ ^ 2) - eisensteinNorm a b)
            = (a + b * μ) * (a + b * μ ^ 2) - secpN * s' := by
                rw [hs']
        _ = secpN * r' - secpN * s' := by
                rw [hr']
    _ = secpN * (r' - s') := by ring

/-- A positive Eisenstein norm below n certifies nonzero scalar action. -/
theorem scalar_action_nonzero_of_norm_lt (a b : ℤ)
    (hpos : 0 < eisensteinNorm a b)
    (hlt : eisensteinNorm a b < secpN) :
    cmIndexAction a b ≠ 0 := by
  intro hzero
  have hdiv := scalar_action_zero_implies_norm_divisible a b hzero
  rcases hdiv with ⟨k, hk⟩
  have hn : 0 < secpN := by norm_num [secpN]
  by_cases hk0 : k ≤ 0
  · have hprod : secpN * k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hn) hk0
    rw [hk] at hpos
    omega
  · have hkge : 1 ≤ k := by omega
    have hprod : secpN ≤ secpN * k := by
      calc
        secpN = secpN * 1 := by ring
        _ ≤ secpN * k :=
          mul_le_mul_of_nonneg_left hkge (le_of_lt hn)
    rw [hk] at hlt
    omega

/-- Every nonzero rounding residual acts nontrivially: its norm is in [1,7]. -/
theorem split_delta_action_nonzero (a b : ℤ)
    (hdelta : splitDeltaA a ≠ 0 ∨ splitDeltaB b ≠ 0) :
    cmIndexAction (splitDeltaA a) (splitDeltaB b) ≠ 0 := by
  have hpos := splitDelta_norm_positive_of_nonzero a b hdelta
  have hbound := splitDelta_norm_le_seven a b
  have hn : 7 < secpN := by norm_num [secpN]
  exact scalar_action_nonzero_of_norm_lt _ _ hpos
    (lt_of_le_of_lt hbound hn)

/-- For a node with norm in (7,n), both children alpha=2q and beta
act nontrivially on the rational subgroup. -/
theorem split_children_scalar_actions_nonzero (a b : ℤ)
    (hlarge : 7 < eisensteinNorm a b)
    (hbelow : eisensteinNorm a b < secpN) :
    cmIndexAction (2 * splitQA a) (2 * splitQB b) ≠ 0 ∧
    cmIndexAction (splitBetaA a) (splitBetaB b) ≠ 0 := by
  obtain ⟨hqpos, hqlt, hbpos, hblt⟩ :=
    balanced_split_children_contract a b hlarge
  have hscale :
      eisensteinNorm (2 * splitQA a) (2 * splitQB b) =
        4 * eisensteinNorm (splitQA a) (splitQB b) := by
    simpa using (eisensteinNorm_scale (2 : ℤ) (splitQA a) (splitQB b))
  have hqbound := splitQ_eighth_bound a b
  have halphaPos : 0 < eisensteinNorm (2 * splitQA a) (2 * splitQB b) := by
    rw [hscale]
    positivity
  have halphaLt :
      eisensteinNorm (2 * splitQA a) (2 * splitQB b) < eisensteinNorm a b := by
    rw [hscale]
    nlinarith [hqbound, hlarge]
  exact ⟨
    scalar_action_nonzero_of_norm_lt _ _ halphaPos (lt_trans halphaLt hbelow),
    scalar_action_nonzero_of_norm_lt _ _ hbpos (lt_trans hblt hbelow)
  ⟩

/-- All four indices needed by a nonexceptional balanced relation are
nonzero on the rational subgroup: the parent, alpha, beta, and delta. -/
theorem balanced_relation_indices_nonzero (a b : ℤ)
    (hlarge : 7 < eisensteinNorm a b)
    (hbelow : eisensteinNorm a b < secpN)
    (hdelta : splitDeltaA a ≠ 0 ∨ splitDeltaB b ≠ 0) :
    cmIndexAction a b ≠ 0 ∧
    cmIndexAction (2 * splitQA a) (2 * splitQB b) ≠ 0 ∧
    cmIndexAction (splitBetaA a) (splitBetaB b) ≠ 0 ∧
    cmIndexAction (splitDeltaA a) (splitDeltaB b) ≠ 0 := by
  have hparentPos : 0 < eisensteinNorm a b := by omega
  have hparent := scalar_action_nonzero_of_norm_lt a b hparentPos hbelow
  have hchildren := split_children_scalar_actions_nonzero a b hlarge hbelow
  have hdelta' := split_delta_action_nonzero a b hdelta
  exact ⟨hparent, hchildren.1, hchildren.2, hdelta'⟩

/-- The original target is the one exceptional root above n; its first split
is separately certified by L144 to have nonzero alpha, beta, and delta. -/
theorem target_root_relation_indices_nonzero :
    cmIndexAction cmA (cmB + 1) ≠ 0 ∧
    cmIndexAction targetAlphaA targetAlphaB ≠ 0 ∧
    cmIndexAction targetBetaA targetBetaB ≠ 0 ∧
    cmIndexAction targetDeltaA targetDeltaB ≠ 0 := by
  have hroot := off_axis_index_action_nonzero
  have hchildren := target_split_action_nonzero
  have hdelta := target_split_delta_action_nonzero
  exact ⟨hroot, hchildren.2.1, hchildren.2.2, hdelta⟩

end ECDLPv2.SecpCMKernelBarrier
