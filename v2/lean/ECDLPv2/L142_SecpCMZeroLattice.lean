import Mathlib
import ECDLPv2.L141_SecpFrobeniusOddIsogeny

/-!
# L142: the exact zero-index lattice of the secp256k1 CM net

Let O_K = Z[omega], omega^2 + omega + 1 = 0, and let
pi = cmA + cmB*omega be the selected CM Frobenius element.  On the
rational subgroup, omega acts by mu = lambda^2 mod n and pi acts as 1.

Consequently the scalar specialization of an index a+b*omega is
(a+b*mu) mod n.  Its kernel is the principal ideal (pi-1), whose norm
and additive index are n.  Two explicit generators of this ideal are

  rho = (cmA-1) + cmB*omega,
  omega*rho = -cmB + (cmA-1-cmB)*omega.

This module certifies the exact arithmetic facts needed for that lattice:
- both displayed vectors map to zero under the scalar specialization;
- their determinant is exactly n (the norm of rho);
- the off-axis index gamma = pi+omega maps to 1+mu, which is nonzero.

The determinant/index argument identifies their span with the full kernel
lattice: the scalar map is onto Z/n, and both sublattices have index n.
That final index comparison is an elementary mathematical deduction; this
module certifies its arithmetic ingredients but does not package the lattice
equality itself as a Lean theorem.  This is the algebraic obstruction behind
the rank-two net degeneracy.  No recurrence algorithm or ECDLP speedup is
claimed here.  The next task is to exploit this lattice while avoiding zero
denominators.
-/

namespace ECDLPv2.SecpCMZeroLattice

open ECDLPv2.SecpCMFrobenius
open ECDLPv2.SecpCMPolylogResidue
open ECDLPv2.SecpFrobeniusOddIsogeny

/-- The CM scalar specialization of an Eisenstein index a+b*omega. -/
def cmIndexAction (a b : ℤ) : ℤ :=
  (a + b * secpGLVOmegaEigenvalue) % secpN

/-- Coordinates of pi-1. -/
def rhoA : ℤ := cmA - 1

def rhoB : ℤ := cmB

/-- Coordinates of omega*(pi-1), using omega^2+omega+1=0. -/
def rhoOmegaA : ℤ := -cmB

def rhoOmegaB : ℤ := cmA - 1 - cmB

/-- The selected CM zero index pi-1 vanishes on the rational subgroup. -/
theorem rho_index_maps_to_zero :
    cmIndexAction rhoA rhoB = 0 := by
  simpa [cmIndexAction, rhoA, rhoB, cmNetScalarIndex] using
    cm_pi_minus_one_index_scalar_is_zero

/-- Multiplying pi-1 by omega gives another zero-lattice vector. -/
theorem omega_rho_index_maps_to_zero :
    cmIndexAction rhoOmegaA rhoOmegaB = 0 := by
  norm_num [cmIndexAction, rhoOmegaA, rhoOmegaB,
    secpGLVOmegaEigenvalue, secpN, cmA, cmB]

/-- The determinant of the two displayed zero-lattice vectors is N(pi-1)=n. -/
theorem zero_lattice_basis_determinant :
    rhoA * rhoOmegaB - rhoOmegaA * rhoB = secpN := by
  calc
    rhoA * rhoOmegaB - rhoOmegaA * rhoB =
        eisensteinNorm (cmA - 1) cmB := by
          simp [rhoA, rhoB, rhoOmegaA, rhoOmegaB, eisensteinNorm]
          ring
    _ = secpN := cm_root_minus_one_has_subgroup_norm

/-- The off-axis CM index pi+omega acts by 1+mu on the rational subgroup. -/
theorem off_axis_index_action :
    cmIndexAction cmA (cmB + 1) =
      (1 + secpGLVOmegaEigenvalue) % secpN := by
  norm_num [cmIndexAction, secpGLVOmegaEigenvalue, secpN, cmA, cmB]

/-- The off-axis index is not in the zero lattice. -/
theorem off_axis_index_action_nonzero :
    cmIndexAction cmA (cmB + 1) ≠ 0 := by
  rw [off_axis_index_action]
  norm_num [secpGLVOmegaEigenvalue, secpN]

/-- The scalar specialization is surjective because the index (1,0) maps to 1. -/
theorem cm_index_action_surjective_witness :
    cmIndexAction 1 0 = 1 := by
  norm_num [cmIndexAction, secpN]

/-- The subgroup order is positive, so the determinant above is nonzero. -/
theorem secp_subgroup_order_positive : 0 < secpN := by
  norm_num [secpN]

/-- Arithmetic certificate for the two kernel vectors and their determinant. -/
theorem zero_lattice_arithmetic_certificate :
    cmIndexAction rhoA rhoB = 0 ∧
    cmIndexAction rhoOmegaA rhoOmegaB = 0 ∧
    rhoA * rhoOmegaB - rhoOmegaA * rhoB = secpN := by
  exact ⟨rho_index_maps_to_zero, omega_rho_index_maps_to_zero,
    zero_lattice_basis_determinant⟩

end ECDLPv2.SecpCMZeroLattice
