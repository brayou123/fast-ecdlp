import Mathlib

/-!
# L135: Ramanujan system and the pointwise Weierstrass vector field

This experiment intentionally keeps two derivations separate.

1. `qRateE4` and `qRateE6` are the classical Ramanujan q-derivatives
   (with E2, E4, E6 treated as rational variables).
2. `serreRateE4` and `serreRateE6` are the weight-corrected Serre derivatives.
   After the normalization Q = E4/36 and R = -E6/216, they satisfy
       D Q = 2 R,   D R = 3 Q^2.
   Consequently Q^3 - R^2 is stationary under this *covariant modular*
   derivation.
3. Separately, on y^2 = x^3 - delta, the pointwise invariant vector field is
       D_z x = 2 y,   D_z y = 3 x^2,   D_z delta = 0.
   Its pointwise jets are recorded below.

No theorem here identifies the modular derivation D with the pointwise D_z.
That bridge is precisely a question for later research; these algebraic identities
alone do not constrain a discrete logarithm k in P = [k]G.
-/

namespace ECDLPv2.RamanujanPointwise

/-- Classical Ramanujan q-derivative of E4. -/
def qRateE4 (E2 E4 E6 : ℚ) : ℚ := (E2 * E4 - E6) / 3

/-- Classical Ramanujan q-derivative of E6. -/
def qRateE6 (E2 E4 E6 : ℚ) : ℚ := (E2 * E6 - E4 ^ 2) / 2

/-- q-derivative of E4^3 - E6^2, obtained from the Ramanujan system. -/
def qRateDiscriminant (E2 E4 E6 : ℚ) : ℚ :=
  3 * E4 ^ 2 * qRateE4 E2 E4 E6 - 2 * E6 * qRateE6 E2 E4 E6

theorem ramanujan_discriminant_q_rate (E2 E4 E6 : ℚ) :
    qRateDiscriminant E2 E4 E6 = E2 * (E4 ^ 3 - E6 ^ 2) := by
  simp [qRateDiscriminant, qRateE4, qRateE6]
  ring

/-- Serre's weight-4 covariant derivative: q d/dq - (4/12) E2. -/
def serreRateE4 (E2 E4 E6 : ℚ) : ℚ :=
  qRateE4 E2 E4 E6 - E2 * E4 / 3

/-- Serre's weight-6 covariant derivative: q d/dq - (6/12) E2. -/
def serreRateE6 (E2 E4 E6 : ℚ) : ℚ :=
  qRateE6 E2 E4 E6 - E2 * E6 / 2

/-- Normalized weight-4 variable Q = E4/36. -/
def normalizedQ (E4 : ℚ) : ℚ := E4 / 36

/-- Normalized weight-6 variable R = -E6/216. -/
def normalizedR (E6 : ℚ) : ℚ := -E6 / 216

/-- Covariant rate of Q under the normalized Serre derivative. -/
def normalizedQRate (E2 E4 E6 : ℚ) : ℚ := serreRateE4 E2 E4 E6 / 36

/-- Covariant rate of R under the normalized Serre derivative. -/
def normalizedRRate (E2 E4 E6 : ℚ) : ℚ := -serreRateE6 E2 E4 E6 / 216

theorem serre_rate_E4 (E2 E4 E6 : ℚ) :
    serreRateE4 E2 E4 E6 = -E6 / 3 := by
  simp [serreRateE4, qRateE4]
  ring

theorem serre_rate_E6 (E2 E4 E6 : ℚ) :
    serreRateE6 E2 E4 E6 = -E4 ^ 2 / 2 := by
  simp [serreRateE6, qRateE6]
  ring

theorem normalized_Q_rate (E2 E4 E6 : ℚ) :
    normalizedQRate E2 E4 E6 = 2 * normalizedR E6 := by
  simp [normalizedQRate, normalizedR, serre_rate_E4]
  ring

theorem normalized_R_rate (E2 E4 E6 : ℚ) :
    normalizedRRate E2 E4 E6 = 3 * normalizedQ E4 ^ 2 := by
  simp [normalizedRRate, normalizedQ, serre_rate_E6]
  ring

/-- The normalized discriminant expression Q^3 - R^2 has zero covariant rate. -/
def normalizedDiscriminantRate (E2 E4 E6 : ℚ) : ℚ :=
  3 * normalizedQ E4 ^ 2 * normalizedQRate E2 E4 E6 -
    2 * normalizedR E6 * normalizedRRate E2 E4 E6

theorem normalized_discriminant_rate_zero (E2 E4 E6 : ℚ) :
    normalizedDiscriminantRate E2 E4 E6 = 0 := by
  rw [normalizedDiscriminantRate, normalized_Q_rate, normalized_R_rate]
  ring

/-! ## Pointwise Weierstrass derivation (a separate variable z) -/

/-- Pointwise x-coordinate velocity on y^2 = x^3 - delta. -/
def curveXRate (x y : ℚ) : ℚ := 2 * y

/-- Pointwise y-coordinate velocity on y^2 = x^3 - delta. -/
def curveYRate (x y : ℚ) : ℚ := 3 * x ^ 2

/-- Derivative of the curve residual y^2 - x^3 + delta, with delta constant. -/
def curveResidualRate (x y : ℚ) : ℚ :=
  2 * y * curveYRate x y - 3 * x ^ 2 * curveXRate x y

theorem curve_residual_rate_zero (x y : ℚ) :
    curveResidualRate x y = 0 := by
  simp [curveResidualRate, curveXRate, curveYRate]
  ring

/-- Second x-jet: D_z^2 x = 6 x^2. -/
theorem x_second_jet (x y : ℚ) :
    2 * curveYRate x y = 6 * x ^ 2 := by
  simp [curveYRate]
  ring

/-- Third x-jet: D_z^3 x = 24 x y. -/
theorem x_third_jet (x y : ℚ) :
    12 * x * curveXRate x y = 24 * x * y := by
  simp [curveXRate]
  ring

/-- Second y-jet: D_z^2 y = 12 x y. -/
theorem y_second_jet (x y : ℚ) :
    6 * x * curveXRate x y = 12 * x * y := by
  simp [curveXRate]
  ring

/-- Fourth x-jet, reduced using y^2 = x^3 - delta. -/
theorem x_fourth_jet (x y delta : ℚ)
    (hcurve : y ^ 2 = x ^ 3 - delta) :
    24 * (curveXRate x y * y + x * curveYRate x y) =
      120 * x ^ 3 - 48 * delta := by
  calc
    24 * (curveXRate x y * y + x * curveYRate x y) =
        48 * y ^ 2 + 72 * x ^ 3 := by
          simp [curveXRate, curveYRate]
          ring
    _ = 120 * x ^ 3 - 48 * delta := by
          rw [hcurve]
          ring

/-- Third y-jet, reduced using y^2 = x^3 - delta. -/
theorem y_third_jet (x y delta : ℚ)
    (hcurve : y ^ 2 = x ^ 3 - delta) :
    12 * (curveXRate x y * y + x * curveYRate x y) =
      60 * x ^ 3 - 24 * delta := by
  calc
    12 * (curveXRate x y * y + x * curveYRate x y) =
        24 * y ^ 2 + 36 * x ^ 3 := by
          simp [curveXRate, curveYRate]
          ring
    _ = 60 * x ^ 3 - 24 * delta := by
          rw [hcurve]
          ring

/-- Weighted scaling preserves y^2 = x^3 - delta. -/
theorem weighted_scaling_preserves_model (u x y delta : ℚ)
    (hcurve : y ^ 2 = x ^ 3 - delta) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 - u ^ 6 * delta := by
  calc
    (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
    _ = u ^ 6 * (x ^ 3 - delta) := by rw [hcurve]
    _ = (u ^ 2 * x) ^ 3 - u ^ 6 * delta := by ring

end ECDLPv2.RamanujanPointwise
