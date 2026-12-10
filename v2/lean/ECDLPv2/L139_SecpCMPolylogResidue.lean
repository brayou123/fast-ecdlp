import Mathlib
import ECDLPv2.L138_SecpCMFrobenius

/-!
# L139: residue obstruction for the first CM p-adic polylogarithm layer

This module separates exact secp256k1 arithmetic from the analytic input.

1. Exact arithmetic identifies the chosen CM root against the standard GLV
   eigenvalue on the prime-order subgroup.
2. Bannai--Kobayashi--Tsuji (2010), Definition 3.1, Lemma 3.2,
   Theorem 3.3, and Proposition 3.10 give the analytic input:
     F_1^(p)(z) = F_1(z) - bar(pi)^(-1) F_1(pi z),
     L_1^(p) = F_1^(p),
     d D_(1,1)^(p) = -F_1^(p) omega,
   and at prime-to-p torsion P,
     D_(1,1)^(p)(P) = Omega_p * e^((p))_(-1,1)(P).
   These theorems are cited, not reproved here.
3. On the characteristic-zero CM lift, the local residue calculation at a
   nonzero Q in ker(pi) is elementary. F_1 has residue 1 at the identity.
   Since pi Q = O and the linear coefficient of pi in the chosen local
   parameter is pi, the pullback F_1(pi z) has residue 1/pi at Q. Thus
   F_1^(p) has residue -1/(pi*bar(pi)) = -1/p, and d D_(1,1)^(p)
   has residue +1/p.

An exact differential of a rational function has zero residue at every
point. Consequently D_(1,1)^(p) has no rational-function primitive on the
complete elliptic curve. This is compatible with its existence as an
overconvergent function on the rigid domain used by BKT.

The Lean Laurent model formalizes the abstract coefficient obstruction and
the exact algebraic residue calculation. It does not derive the analytic
local expansion on the canonical lift, formalize CM uniformization, or
formalize the p-adic special-value formula. The geometric residue input is
therefore an explicitly documented analytic hypothesis, not a theorem
proved by this Lean file.
-/

namespace ECDLPv2.SecpCMPolylogResidue

open ECDLPv2.SecpCMFrobenius

/-- Standard GLV scalar eigenvalue for the nontrivial secp256k1 endomorphism.
The value is documented by bitcoin-core/secp256k1's Sage parameter file. -/
def secpGLVLambda : ℤ :=
  37718080363155996902926221483475020450927657555482586988616620542887997980018

/-- The GLV eigenvalue is a nontrivial cube root of unity modulo n. -/
theorem glv_lambda_square_cubic_root :
    (secpGLVLambda ^ 2 + secpGLVLambda + 1) % secpN = 0 := by
  norm_num [secpGLVLambda, secpN]

/-- The chosen CM root is arithmetically compatible with the conjugate GLV
 eigenvalue: a + b*lambda^2 = 1 modulo n. The interpretation of this
congruence as the geometric Frobenius action uses the CM identification. -/
theorem cm_frobenius_root_matches_glv_conjugate :
    (cmA + cmB * secpGLVLambda ^ 2) % secpN = 1 := by
  norm_num [cmA, cmB, secpN, secpGLVLambda]

/-- The principal coefficient of Theta^(p) at w^(-1) cancels. -/
def thetaModifiedPoleCoefficient (barPi : ℚ) : ℚ :=
  1 - barPi⁻¹ * barPi

/-- The constant coefficient of Theta^(p) is F_1(z)-bar(pi)^(-1)F_1(pi z). -/
def thetaModifiedConstantCoefficient (barPi f1 f1AtPi : ℚ) : ℚ :=
  f1 - barPi⁻¹ * f1AtPi

/-- Multiplication by exp(-F_1(z)w) changes the constant coefficient by
minus F_1(z) times the pole coefficient. -/
def xiModifiedConstantCoefficient (barPi f1 f1AtPi : ℚ) : ℚ :=
  thetaModifiedConstantCoefficient barPi f1 f1AtPi -
    f1 * thetaModifiedPoleCoefficient barPi

theorem theta_modified_pole_cancels (barPi : ℚ) (hbarPi : barPi ≠ 0) :
    thetaModifiedPoleCoefficient barPi = 0 := by
  unfold thetaModifiedPoleCoefficient
  field_simp [hbarPi]
  <;> ring

theorem p_modified_connection_first_coefficient
    (barPi f1 f1AtPi : ℚ) (hbarPi : barPi ≠ 0) :
    xiModifiedConstantCoefficient barPi f1 f1AtPi =
      f1 - barPi⁻¹ * f1AtPi := by
  unfold xiModifiedConstantCoefficient thetaModifiedConstantCoefficient
  rw [theta_modified_pole_cancels barPi hbarPi]
  simp

/-- Principal-part residue of F_1(pi z) at a nonzero point Q with pi Q = O.
The local parameter is normalized so that pi acts to first order by pi. -/
def pulledBackSimplePoleResidue (pi : ℚ) : ℚ := pi⁻¹

/-- Residue of F_1^(p) at Q: the unmodified F_1 term is regular there. -/
def frobeniusCorrectedResidue (pi barPi : ℚ) : ℚ :=
  -barPi⁻¹ * pulledBackSimplePoleResidue pi

/-- Residue of dD_(1,1)^(p) at the same point. -/
def d11DifferentialResidue (pi barPi : ℚ) : ℚ :=
  -frobeniusCorrectedResidue pi barPi

theorem frobenius_corrected_residue_eq_neg_inv_prime
    (pi barPi p : ℚ) (hpi : pi ≠ 0) (hbarPi : barPi ≠ 0)
    (hNorm : pi * barPi = p) :
    frobeniusCorrectedResidue pi barPi = -p⁻¹ := by
  unfold frobeniusCorrectedResidue pulledBackSimplePoleResidue
  rw [← hNorm]
  field_simp [hpi, hbarPi]
  <;> ring

theorem d11_residue_eq_inv_prime
    (pi barPi p : ℚ) (hpi : pi ≠ 0) (hbarPi : barPi ≠ 0)
    (hNorm : pi * barPi = p) :
    d11DifferentialResidue pi barPi = p⁻¹ := by
  unfold d11DifferentialResidue
  rw [frobenius_corrected_residue_eq_neg_inv_prime pi barPi p hpi hbarPi hNorm]
  ring

theorem d11_residue_is_nonzero
    (pi barPi p : ℚ) (hp : p ≠ 0) (hpi : pi ≠ 0)
    (hbarPi : barPi ≠ 0) (hNorm : pi * barPi = p) :
    d11DifferentialResidue pi barPi ≠ 0 := by
  rw [d11_residue_eq_inv_prime pi barPi p hpi hbarPi hNorm]
  exact inv_ne_zero hp

/-- Laurent coefficients in a local parameter u. The coefficient at -1
is the residue of a differential f(u) du. -/
abbrev LaurentCoefficients := ℤ → ℚ

def LaurentResidue (f : LaurentCoefficients) : ℚ := f (-1)

/-- Coefficients of the formal derivative: if F(u)=sum a_n u^n, then
F'(u)=sum (n+1)a_(n+1) u^n. -/
def LaurentDerivative (f : LaurentCoefficients) : LaurentCoefficients :=
  fun n => (n + 1 : ℚ) * f (n + 1)

/-- Every exact Laurent differential has zero residue. -/
theorem exact_laurent_differential_has_zero_residue
    (f : LaurentCoefficients) :
    LaurentResidue (LaurentDerivative f) = 0 := by
  norm_num [LaurentResidue, LaurentDerivative]

/-- Local Laurent-model formulation of a rational primitive. -/
def HasLaurentPrimitive (r : ℚ) : Prop :=
  ∃ f : LaurentCoefficients,
    LaurentResidue (LaurentDerivative f) = r

/-- Nonzero local residue rules out a rational-function primitive. -/
theorem d11_has_no_rational_laurent_primitive
    (pi barPi p : ℚ) (hp : p ≠ 0) (hpi : pi ≠ 0)
    (hbarPi : barPi ≠ 0) (hNorm : pi * barPi = p) :
    ¬ HasLaurentPrimitive (d11DifferentialResidue pi barPi) := by
  rintro ⟨f, hf⟩
  have hzero := exact_laurent_differential_has_zero_residue f
  rw [hf] at hzero
  exact (d11_residue_is_nonzero pi barPi p hp hpi hbarPi hNorm) hzero

end ECDLPv2.SecpCMPolylogResidue
