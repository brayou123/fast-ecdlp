import Mathlib
import ECDLPv2.L142_SecpCMZeroLattice

/-!
# L143: arithmetic of the CM zero-lattice shift and its recurrence obstruction

Put rho = pi - 1 = (cmA - 1) + cmB*omega and gamma = pi + omega.
For q in Z define phi_q = gamma + q*rho.  Thus

  phi_q = (cmA + q*(cmA-1)) + (cmB+1+q*cmB)*omega.

The exact scalar action of every phi_q on E(F_p) is the same as that of
phi_0 = gamma, because rho acts as zero.  Its degree is the quadratic
polynomial

  deg(phi_q) = d0 + q*(d0+n-1) + q^2*n,
  d0 = N(pi+omega) = n + cmA + cmB.

In particular phi_{-1}=1+omega is a unit of norm one.  The arithmetic
lemmas below certify these statements and provide the general finite-index
closure lemma: once a proposed lattice is known to be contained in a kernel
and both indices have been calculated to be equal and finite, the lattices
are equal.  The determinant/index calculation for the concrete span is the
usual two-dimensional determinant argument; it is not silently treated as
an additional Lean theorem here.

The analytic recurrence is recorded explicitly, but is NOT formalized as a
Lean theorem.  Stange, "Division polynomials for arbitrary isogenies"
(Research in Number Theory 12 (2026), Theorem 5.1), gives, for unbiased
isogenies (so the hat factors are 1),

  Psi_(alpha+beta) Psi_(alpha-beta) / (Psi_alpha^2 Psi_beta^2)
    = x o beta - x o alpha.

Specialize alpha=phi_q and beta=rho.  At a nonzero rational point P,
 rho(P)=O while phi_q(P)=gamma(P) != O.  Since rho is separable with
 differential -1, Psi_rho has a simple zero at P.  Taking the local limit
 gives

  U_(q+1)(P) U_(q-1)(P) = c_P^2 U_q(P)^2,
  U_q(P)=Psi_(phi_q)(P),

where c_P is the first local coefficient of Psi_rho at P.  The factor is a
square.  Hence this recurrence controls products, not a single translated
value.  At q=0 it determines U_0(P)^2 from U_1(P) and U_{-1}(P), but does
not select the sign of U_0(P).  Since p = 3 mod 4, the two roots U_0 and -U_0
have opposite quadratic characters.  This is the precise remaining
one-bit ambiguity; no parity oracle or ECDLP speedup is claimed.

Using also the relation-to-x identity with alpha=pi and beta=1, together
with the standard normalized values Psi_pi=Psi_1=1, the local coefficient
can be expressed as c_P = 2*y(P)/Psi_(pi+1)(P) when the local parameter is
normalized by omega_E=dx/(2y).  Thus the q=0 relation becomes

  Psi_(pi+omega)(P)^2
    = Psi_(phi_1)(P) * Psi_(1+omega)(P) * Psi_(pi+1)(P)^2
        / (4*y(P)^2),
  phi_1 = 2*pi + omega - 1.

Here Psi_(1+omega) is the nonzero constant determined by the differential
of the unit automorphism 1+omega.  This last geometric specialization and
its normalization are stated as a derived research identity, not asserted
as Lean-checked content of this module.  Evaluating both Psi_(pi+1)(P) and Psi_(phi_1)(P) remains
the hard subproblem; their degrees are still on the order of n (the latter
has degree 4*n + 2*cmA + 2*cmB - 1).
-/

namespace ECDLPv2.SecpCMKernelShiftRecurrence

open ECDLPv2.SecpCMFrobenius
open ECDLPv2.SecpFrobeniusOddIsogeny
open ECDLPv2.SecpCMZeroLattice

/-- First Eisenstein coordinate of phi_q = (pi+omega) + q(pi-1). -/
def shiftA (q : ℤ) : ℤ := cmA + q * (cmA - 1)

/-- Second Eisenstein coordinate of phi_q = (pi+omega) + q(pi-1). -/
def shiftB (q : ℤ) : ℤ := cmB + 1 + q * cmB

/-- Degree (Eisenstein norm) of the translated CM index phi_q. -/
def shiftDegree (q : ℤ) : ℤ := eisensteinNorm (shiftA q) (shiftB q)

/-- Degree of the initial off-axis index pi+omega, in terms of n. -/
theorem gamma_degree_eq :
    eisensteinNorm cmA (cmB + 1) = secpN + cmA + cmB := by
  have hn : eisensteinNorm (cmA - 1) cmB = secpN :=
    cm_root_minus_one_has_subgroup_norm
  rw [← hn]
  unfold eisensteinNorm
  ring

/-- Exact quadratic degree law along the zero-lattice direction. -/
theorem shift_degree_quadratic (q : ℤ) :
    shiftDegree q =
      eisensteinNorm cmA (cmB + 1) +
        q * (eisensteinNorm cmA (cmB + 1) + secpN - 1) +
        q ^ 2 * secpN := by
  have hn : eisensteinNorm (cmA - 1) cmB = secpN :=
    cm_root_minus_one_has_subgroup_norm
  rw [← hn]
  unfold shiftDegree shiftA shiftB eisensteinNorm
  ring

/-- The adjacent translate phi_{-1} is exactly the unit 1+omega. -/
theorem shift_minus_one_coordinates :
    shiftA (-1) = 1 ∧ shiftB (-1) = 1 := by
  constructor <;> simp [shiftA, shiftB] <;> ring

/-- The norm of the unit translate phi_{-1}=1+omega is one. -/
theorem shift_minus_one_degree : shiftDegree (-1) = 1 := by
  rw [shift_degree_quadratic]
  ring

/-- The next translate phi_1 still has degree on the order of n. -/
theorem shift_plus_one_degree :
    shiftDegree 1 = 4 * secpN + 2 * cmA + 2 * cmB - 1 := by
  rw [shift_degree_quadratic, gamma_degree_eq]
  ring

/-- The translate phi_{-2} also has degree on the order of n. -/
theorem shift_minus_two_degree :
    shiftDegree (-2) = secpN - cmA - cmB + 2 := by
  rw [shift_degree_quadratic, gamma_degree_eq]
  ring

/-- The kernel direction rho contributes zero to the scalar specialization. -/
theorem rho_scalar_argument_mod_zero :
    ((cmA - 1) + cmB * secpGLVOmegaEigenvalue) % secpN = 0 := by
  simpa [cmIndexAction, rhoA, rhoB] using rho_index_maps_to_zero

/-- Every translate phi_q has exactly the same scalar action as phi_0=pi+omega. -/
theorem shift_same_scalar_action (q : ℤ) :
    cmIndexAction (shiftA q) (shiftB q) =
      cmIndexAction cmA (cmB + 1) := by
  have hz : ((cmA - 1) + cmB * secpGLVOmegaEigenvalue) % secpN = 0 :=
    rho_scalar_argument_mod_zero
  have hzq :
      (q * ((cmA - 1) + cmB * secpGLVOmegaEigenvalue)) % secpN = 0 := by
    rw [Int.mul_emod, hz]
    simp
  unfold cmIndexAction shiftA shiftB
  have harg :
      cmA + q * (cmA - 1) + (cmB + 1 + q * cmB) *
          secpGLVOmegaEigenvalue =
        (cmA + (cmB + 1) * secpGLVOmegaEigenvalue) +
          q * ((cmA - 1) + cmB * secpGLVOmegaEigenvalue) := by
    ring
  rw [harg, Int.add_emod, hzq]
  simp

/-- None of these translated indices acts as zero on the rational subgroup. -/
theorem shift_scalar_action_nonzero (q : ℤ) :
    cmIndexAction (shiftA q) (shiftB q) ≠ 0 := by
  rw [shift_same_scalar_action]
  exact off_axis_index_action_nonzero

/-- If two additive subgroups have the same finite index and one is contained
in the other, they are equal.  This is the final index-comparison step used
when the determinant of a rank-two lattice has been computed. -/
theorem addSubgroup_eq_of_le_of_index_eq
    {G : Type*} [AddCommGroup G]
    (H K : AddSubgroup G) (hHK : H ≤ K)
    (hindex : H.index = K.index) (hKpos : 0 < K.index) : H = K := by
  apply le_antisymm hHK
  apply AddSubgroup.relIndex_eq_one.mp
  have hmul := AddSubgroup.relIndex_mul_index hHK
  have hmul' : H.relIndex K * K.index = 1 * K.index := by
    simpa [hindex] using hmul
  exact Nat.eq_of_mul_eq_mul_right hKpos hmul'

/-- Algebraic form of the q=0 kernel-shift consequence: a squared recurrence
coefficient determines the middle value only up to a square root. -/
theorem middle_value_square_from_shift
    {K : Type*} [Field K]
    (uMinus uZero uPlus c : K) (hc : c ≠ 0)
    (hrec : uPlus * uMinus = c ^ 2 * uZero ^ 2) :
    uZero ^ 2 = (uPlus * uMinus) / c ^ 2 := by
  calc
    uZero ^ 2 = (c ^ 2 * uZero ^ 2) / c ^ 2 := by
      field_simp [hc] <;> ring
    _ = (uPlus * uMinus) / c ^ 2 := by rw [← hrec]

end ECDLPv2.SecpCMKernelShiftRecurrence
