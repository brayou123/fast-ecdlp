import Mathlib
import ECDLPv2.L138_SecpCMFrobenius
import ECDLPv2.L139_SecpCMPolylogResidue
import ECDLPv2.L140_SecpPolylogNetScalarLaw

/-!
# L141: the odd-degree (Frobenius + 1) isogeny and the degenerate CM net

Let pi be the CM Frobenius on secp256k1.  Its reduction acts as identity on
E(F_p), while the nontrivial CM automorphism omega acts as the known GLV
scalar mu = lambda^2 (with the chosen CM embedding).  Therefore

  alpha = pi + 1 acts as [2] on E(F_p),
  deg(alpha) = N(pi+1) = p + t + 1,
  deg(alpha)-4 = p+t-3 is odd.

The unbiased-isogeny chain rule (Stange 2026, Theorem 3.3) applied to alpha
and [k], and then to [2] and [k], gives the exact conditional identity

  Psi_alpha(P)/Psi_2(P)
    = (Psi_alpha(G)/Psi_2(G))^(k^2) / Psi_k(G)^(p+t-3),

for P=[k]G in the prime-order rational subgroup.  Since the final exponent
is odd, the quadratic character of the right side contains the quadratic
character of Psi_k(G), up to the known base-point factor raised to k.
Combining this with the standard EDS normalization phi(P)=Psi_k(G)*phi(G)^(k^2)
creates a candidate parity relation.  It is only a candidate until the
isogeny value Psi_(pi+1)(P) and the base square class are actually computed.

Critical obstruction: the rank-two net indexed by 1 and omega, specialized
at an F_p-rational point P, has the known nonzero zero-index pi-1, because
(pi-1)(P)=O.  Equivalently, omega(P)=[mu]P, so the two point inputs are
linearly dependent.  The standard fast rank-two-net algorithm cited in the
README assumes a non-degenerate net; its complexity theorem therefore does
not apply to this specialization.  The next research task is a lattice-aware
recurrence which handles this known zero lattice, not an unjustified claim
that the ordinary O(log^2 p) algorithm already evaluates Psi_(pi+1)(P).

This module formalizes exact arithmetic and the chain-rule algebraic
consequence.  It does not formalize the isogeny chain rule, CM reduction,
p-adic Coleman integration, or an ECDLP algorithm.
-/

namespace ECDLPv2.SecpFrobeniusOddIsogeny

open ECDLPv2.SecpCMFrobenius
open ECDLPv2.SecpCMPolylogResidue

/-- The GLV scalar by which omega acts on the rational subgroup for the
chosen embedding omega -> lambda^2. -/
def secpGLVOmegaEigenvalue : ℤ :=
  78074008874160198520644763525212887401909906723592317393988542598630163514318

/-- CM endomorphism index (u,v) acts on the rational subgroup by u+v*mu. -/
def cmNetScalarIndex (u v : ℤ) : ℤ :=
  u + v * secpGLVOmegaEigenvalue

/-- Exact degree N(pi+1). -/
def cmPiPlusOneDegree : ℤ :=
  eisensteinNorm (cmA + 1) cmB

/-- Exact odd exponent appearing after cancelling the [2] chain rule. -/
def cmOddEdsExponent : ℤ :=
  cmPiPlusOneDegree - 4

/-- Even exponent whose power is a square in the character identity. -/
def cmEdsSquareExponent : ℤ :=
  cmPiPlusOneDegree - 5

/-- Eisenstein norm under translation by one. -/
theorem eisenstein_norm_add_one (a b : ℤ) :
    eisensteinNorm (a + 1) b = eisensteinNorm a b + (2 * a - b) + 1 := by
  unfold eisensteinNorm
  ring

/-- The selected omega eigenvalue is lambda squared modulo n. -/
theorem glv_omega_eigenvalue_is_lambda_sq :
    secpGLVOmegaEigenvalue % secpN = secpGLVLambda ^ 2 % secpN := by
  norm_num [secpGLVOmegaEigenvalue, secpGLVLambda, secpN]

/-- The degree of pi+1 is exactly p+t+1. -/
theorem cm_pi_plus_one_degree_eq :
    cmPiPlusOneDegree = secpP + secpTrace + 1 := by
  calc
    cmPiPlusOneDegree =
        eisensteinNorm cmA cmB + (2 * cmA - cmB) + 1 := by
          unfold cmPiPlusOneDegree
          exact eisenstein_norm_add_one cmA cmB
    _ = secpP + secpTrace + 1 := by
          rw [cm_root_has_secp_norm, cm_root_has_secp_trace]

/-- The degree p+t+1 is odd. -/
theorem cm_pi_plus_one_degree_is_odd :
    cmPiPlusOneDegree % 2 = 1 := by
  rw [cm_pi_plus_one_degree_eq]
  norm_num [secpP, secpTrace]

/-- The exponent p+t-3 is odd, so it preserves quadratic character. -/
theorem cm_pi_plus_one_eds_exponent_is_odd :
    cmOddEdsExponent % 2 = 1 := by
  rw [cmOddEdsExponent, cm_pi_plus_one_degree_eq]
  norm_num [secpP, secpTrace]

/-- The exponent p+t-4 is even, so the remaining EDS power is a square. -/
theorem cm_pi_plus_one_square_factor_is_even :
    cmEdsSquareExponent % 2 = 0 := by
  rw [cmEdsSquareExponent, cm_pi_plus_one_degree_eq]
  norm_num [secpP, secpTrace]

/-- pi-1 is a nonzero CM index, despite acting as zero on every rational
point. -/
theorem cm_pi_minus_one_index_is_nonzero : cmA - 1 ≠ 0 := by
  norm_num [cmA]

/-- The CM index pi-1 maps to zero on the rational subgroup. -/
theorem cm_pi_minus_one_index_scalar_is_zero :
    cmNetScalarIndex (cmA - 1) cmB % secpN = 0 := by
  norm_num [cmNetScalarIndex, cmA, cmB, secpN, secpGLVOmegaEigenvalue]

/-- The neighboring CM index pi+1 acts as [2] on the rational subgroup. -/
theorem cm_pi_plus_one_index_scalar_is_two :
    cmNetScalarIndex (cmA + 1) cmB % secpN = 2 := by
  norm_num [cmNetScalarIndex, cmA, cmB, secpN, secpGLVOmegaEigenvalue]

/-- The rank-two index vector (pi-1) is not the zero vector, but its
specialization at an F_p-rational point is the identity point. -/
theorem cm_net_has_known_nonzero_zero_index :
    cmNetScalarIndex (cmA - 1) cmB % secpN = 0 ∧ cmA - 1 ≠ 0 := by
  exact ⟨cm_pi_minus_one_index_scalar_is_zero,
    cm_pi_minus_one_index_is_nonzero⟩

/-- Two commuting isogeny chain-rule equations, one for alpha=pi+1 and
one for [2], imply the division-value identity after cancelling Psi_k(G)^4.

`alphaAtP` is Psi_(pi+1)(P), `twoAtP` is Psi_2(P), `scalarAtG` is Psi_k(G),
`alphaAtG` is Psi_(pi+1)(G), `twoAtG` is Psi_2(G), and `scalarAtTwo`
is Psi_k(2G). -/
theorem plus_one_two_step_chain_identity
    (alphaAtP alphaAtG twoAtP twoAtG scalarAtG scalarAtTwo : ℚ)
    (degree k : ℕ)
    (hdegree : 4 ≤ degree)
    (hScalar : scalarAtG ≠ 0)
    (hAlphaChain :
      alphaAtP * scalarAtG ^ degree =
        scalarAtTwo * alphaAtG ^ (k ^ 2))
    (hDoubleChain :
      scalarAtTwo * twoAtG ^ (k ^ 2) =
        twoAtP * scalarAtG ^ 4) :
    alphaAtP * twoAtG ^ (k ^ 2) * scalarAtG ^ (degree - 4) =
      twoAtP * alphaAtG ^ (k ^ 2) := by
  have hPow :
      scalarAtG ^ (degree - 4) * scalarAtG ^ 4 = scalarAtG ^ degree := by
    calc
      scalarAtG ^ (degree - 4) * scalarAtG ^ 4 =
          scalarAtG ^ ((degree - 4) + 4) := by rw [pow_add]
      _ = scalarAtG ^ degree := by rw [Nat.sub_add_cancel hdegree]
  have hProduct :
      alphaAtP * scalarAtG ^ degree * twoAtG ^ (k ^ 2) =
        twoAtP * scalarAtG ^ 4 * alphaAtG ^ (k ^ 2) := by
    calc
      alphaAtP * scalarAtG ^ degree * twoAtG ^ (k ^ 2) =
          (scalarAtTwo * alphaAtG ^ (k ^ 2)) * twoAtG ^ (k ^ 2) := by
            rw [hAlphaChain]
      _ = (scalarAtTwo * twoAtG ^ (k ^ 2)) * alphaAtG ^ (k ^ 2) := by ring
      _ = twoAtP * scalarAtG ^ 4 * alphaAtG ^ (k ^ 2) := by
            rw [hDoubleChain]
  have hCancelled :
      (alphaAtP * twoAtG ^ (k ^ 2) * scalarAtG ^ (degree - 4)) *
          scalarAtG ^ 4 =
        (twoAtP * alphaAtG ^ (k ^ 2)) * scalarAtG ^ 4 := by
    calc
      (alphaAtP * twoAtG ^ (k ^ 2) * scalarAtG ^ (degree - 4)) *
          scalarAtG ^ 4 =
          alphaAtP * (scalarAtG ^ (degree - 4) * scalarAtG ^ 4) *
            twoAtG ^ (k ^ 2) := by ring
      _ = alphaAtP * scalarAtG ^ degree * twoAtG ^ (k ^ 2) := by
            rw [hPow]
      _ = twoAtP * scalarAtG ^ 4 * alphaAtG ^ (k ^ 2) := hProduct
      _ = (twoAtP * alphaAtG ^ (k ^ 2)) * scalarAtG ^ 4 := by ring
  exact (mul_right_cancel₀ (pow_ne_zero 4 hScalar)) hCancelled

/-- Abstract square-class bridge for the candidate parity oracle.  Here
`r` is Psi_(pi+1)(P)/Psi_2(P), `c` is the same ratio at G, `w` is
Psi_k(G), and `phiAtP = w * phiAtG^(k^2)` is the EDS normalization
from Lauter--Stange.  The leftover exponent `degree-5` is even for
secp256k1, so it contributes only a square factor. -/
theorem plus_one_eds_square_class_identity
    (r c w phiAtP phiAtG : ℚ) (degree k : ℕ)
    (hdegree : 5 ≤ degree)
    (hChain : r * w ^ (degree - 4) = c ^ (k ^ 2))
    (hPhi : phiAtP = w * phiAtG ^ (k ^ 2)) :
    r * phiAtP * w ^ (degree - 5) =
      (c * phiAtG) ^ (k ^ 2) := by
  have hExponent : degree - 4 = (degree - 5) + 1 := by omega
  have hPower : w * w ^ (degree - 5) = w ^ (degree - 4) := by
    rw [hExponent, pow_succ]
    ring
  rw [hPhi]
  calc
    r * (w * phiAtG ^ (k ^ 2)) * w ^ (degree - 5) =
        (r * w ^ (degree - 4)) * phiAtG ^ (k ^ 2) := by
          calc
            r * (w * phiAtG ^ (k ^ 2)) * w ^ (degree - 5) =
                r * (w * w ^ (degree - 5)) * phiAtG ^ (k ^ 2) := by ring
            _ = (r * w ^ (degree - 4)) * phiAtG ^ (k ^ 2) := by rw [hPower]
    _ = c ^ (k ^ 2) * phiAtG ^ (k ^ 2) := by rw [hChain]
    _ = (c * phiAtG) ^ (k ^ 2) := by rw [mul_pow]

end ECDLPv2.SecpFrobeniusOddIsogeny
