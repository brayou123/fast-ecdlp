import Mathlib

/-!
# L138: exact CM--Frobenius arithmetic for secp256k1

Curve: E : y^2 = x^3 + 7 over F_p, with the standard secp256k1 prime p
and prime subgroup order n.

The curve has j = 0 and CM by O_K = Z[omega], where
K = Q(sqrt(-3)) and omega = (-1 + sqrt(-3))/2, so
N(a + b*omega) = a^2 - a*b + b^2 and Tr(a + b*omega) = 2*a - b.

Let t = p + 1 - n.  The exact integers below give one of the two conjugate
CM Frobenius roots pi = a + b*omega.  Which conjugate is the geometric
Frobenius is fixed by the choice of prime of K above p; the arithmetic here
certifies the trace, norm, and norm of pi-1 for either conjugate.

The key identity is N(pi - 1) = n.  With the Frobenius-compatible choice,
E(F_p) = ker(pi - 1), so the rational subgroup is the one-dimensional
O_K/(pi-1)-module of size n.  The file certifies the exact arithmetic; it
does not formalize CM theory, the endomorphism action, or the p-adic
elliptic polylogarithm.

Research consequence recorded in README_AR.md:
for an F_p-rational nonzero n-torsion point P, the first Frobenius/polylog
splitting parameter in Bannai--Kobayashi--Tsuji, Lemma 5.1, satisfies
(1 - sigma / conjugate(pi))*F_{P,1}(0) = F_1^(p)(P).
Since the canonical prime-to-p torsion lift of P is Frobenius-fixed,
sigma fixes this scalar.  Thus its degree-one value reduces to the rational
function F_1^(p)(P), and is not a new point invariant.  The first genuinely
interesting candidate is the next coefficient D_{1,1}^(p), with

  d D_{1,1}^(p) = - L_1^(p) * omega_E,

from Theorem 3.6.  Its rational-exactness / genuinely overconvergent status
is the next test; this file deliberately does not pretend to settle it.
-/

namespace ECDLPv2.SecpCMFrobenius

def secpP : ℤ :=
  115792089237316195423570985008687907853269984665640564039457584007908834671663

def secpN : ℤ :=
  115792089237316195423570985008687907852837564279074904382605163141518161494337

def secpTrace : ℤ :=
  432420386565659656852420866390673177327

def cmA : ℤ :=
  367917413016453100223835821029139468249

def cmB : ℤ :=
  303414439467246543595250775667605759171

/-- Norm of `a + b*omega` for `omega^2 + omega + 1 = 0`. -/
def eisensteinNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- The secp256k1 field prime is 1 modulo 3, hence splits in Q(sqrt(-3)). -/
theorem secp_prime_splits_mod_three : secpP % 3 = 1 := by
  norm_num [secpP]

/-- The trace computed from the curve cardinality is p + 1 - n. -/
theorem secp_frobenius_trace_from_cardinality :
    secpP + 1 - secpN = secpTrace := by
  norm_num [secpP, secpN, secpTrace]

/-- The CM root has the required Frobenius trace. -/
theorem cm_root_has_secp_trace : 2 * cmA - cmB = secpTrace := by
  norm_num [cmA, cmB, secpTrace]

/-- The CM root has norm p. -/
theorem cm_root_has_secp_norm : eisensteinNorm cmA cmB = secpP := by
  norm_num [eisensteinNorm, cmA, cmB, secpP]

/-- The CM Frobenius root minus one has norm exactly the secp subgroup order. -/
theorem cm_root_minus_one_has_subgroup_norm :
    eisensteinNorm (cmA - 1) cmB = secpN := by
  norm_num [eisensteinNorm, cmA, cmB, secpN]

/-- General norm identity: N(alpha - 1) = N(alpha) - Tr(alpha) + 1. -/
theorem eisenstein_norm_sub_one (a b : ℤ) :
    eisensteinNorm (a - 1) b = eisensteinNorm a b - (2 * a - b) + 1 := by
  unfold eisensteinNorm
  ring

/-- The discriminant identity underlying the two conjugate CM roots. -/
theorem cm_root_discriminant_identity :
    3 * cmB ^ 2 = 4 * secpP - secpTrace ^ 2 := by
  norm_num [cmB, secpP, secpTrace]

end ECDLPv2.SecpCMFrobenius
