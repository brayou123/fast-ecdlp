import Mathlib

/-!
# L136: the Ramanujan--Weierstrass heat bridge and its descent to the curve

Analytic input (not reproved in this file): with the modified Weierstrass
functions used in the theta-function convention,

  P(z,τ) = ℘(z,τ) + (π²/3) E₂(τ),
  ζ(z,τ) = -∂z log θ₁(z,τ),

one has the heat identity

  2πi ∂τ P = ζ ∂z P - P² + (1/2) ∂z² P.

Also ζ(z+τ)=ζ(z)-2πi, while P and its z-derivatives are elliptic.

This file formalizes the algebraic consequences of that identity.  It does
NOT formalize the theta heat equation itself, nor does it identify the
complex analytic family with the finite-field secp256k1 group.

The key diagnostic is that the quasi-period defect cancels in the natural
horizontal/covariant combination. On the j=0 fibre (g₂=0), the descended
quantity is only

  2 x² - 2 a x - a²,   where a=(π²/3)E₂ and x=℘(z).

Thus the single-point heat bridge descends to a function of the already-known
x-coordinate. It supplies no extra scalar distinguishing P=[k]G.
-/

namespace ECDLPv2.RamanujanHeatDescent

/-- Right-hand side of the theta/Weierstrass heat identity.

`zeta`, `p`, `dp`, and `d2p` stand for ζ, P, ∂z P, and ∂z² P.
The factor `2πi` has been absorbed into the name `tauRate` below.
-/
def heatTauRate (zeta p dp d2p : ℚ) : ℚ :=
  zeta * dp - p ^ 2 + d2p / 2

/-- The heat right-hand side after a quasi-period shift ζ ↦ ζ - periodJump.
`periodJump` represents the quasi-period jump (2πi for z ↦ z+τ).
-/
theorem heat_rate_quasiperiod_defect
    (periodJump zeta p dp d2p : ℚ) :
    heatTauRate (zeta - periodJump) p dp d2p =
      heatTauRate zeta p dp d2p - periodJump * dp := by
  unfold heatTauRate
  ring

/-- Horizontal/covariant modular rate: subtract the ζ ∂zP transport term. -/
def horizontalHeatRate (zeta p dp d2p : ℚ) : ℚ :=
  heatTauRate zeta p dp d2p - zeta * dp

/-- The horizontal rate is unchanged by the quasi-period jump. -/
theorem horizontal_rate_period_invariant
    (periodJump zeta p dp d2p : ℚ) :
    heatTauRate (zeta - periodJump) p dp d2p - (zeta - periodJump) * dp =
      horizontalHeatRate zeta p dp d2p := by
  change ((zeta - periodJump) * dp - p ^ 2 + d2p / 2)
      - (zeta - periodJump) * dp =
    (zeta * dp - p ^ 2 + d2p / 2) - zeta * dp
  ring

/-- After removing the transport term, ζ itself disappears. -/
theorem horizontal_rate_cancels_zeta
    (zeta p dp d2p : ℚ) :
    horizontalHeatRate zeta p dp d2p = -p ^ 2 + d2p / 2 := by
  change (zeta * dp - p ^ 2 + d2p / 2) - zeta * dp =
    -p ^ 2 + d2p / 2
  ring

/-- Weierstrass second derivative: ℘'' = 6℘² - g₂/2. -/
def wpSecondRate (x g2 : ℚ) : ℚ := 6 * x ^ 2 - g2 / 2

/-- Modified Weierstrass coordinate P = ℘ + a, where a=(π²/3)E₂. -/
def modifiedWp (x a : ℚ) : ℚ := x + a

/-- The pointwise heat rate after the horizontal correction, expressed in
Weierstrass coordinates x=℘ and y=℘'/2. -/
def pointHeatHorizontalRate (zeta x y a g2 : ℚ) : ℚ :=
  horizontalHeatRate zeta (modifiedWp x a) (2 * y) (wpSecondRate x g2)

/-- The descended horizontal heat rate depends only on x, a, and g₂;
all dependence on ζ and y has cancelled. -/
theorem point_heat_horizontal_rate_eq
    (zeta x y a g2 : ℚ) :
    pointHeatHorizontalRate zeta x y a g2 =
      2 * x ^ 2 - 2 * a * x - a ^ 2 - g2 / 4 := by
  unfold pointHeatHorizontalRate horizontalHeatRate modifiedWp wpSecondRate
  unfold heatTauRate
  ring

/-- On the j=0 fibre, g₂=0. The resulting single-point quantity is a
polynomial in the existing x-coordinate and the modular shift a. -/
theorem j0_point_heat_horizontal_rate_eq
    (zeta x y a : ℚ) :
    pointHeatHorizontalRate zeta x y a 0 =
      2 * x ^ 2 - 2 * a * x - a ^ 2 := by
  rw [point_heat_horizontal_rate_eq]
  ring

/-- The descended quantity is insensitive to the sign of y (the point
involution (x,y) ↦ (x,-y)). -/
theorem j0_point_heat_rate_y_sign_invariant
    (zeta x y a : ℚ) :
    pointHeatHorizontalRate zeta x y a 0 =
      pointHeatHorizontalRate zeta x (-y) a 0 := by
  rw [j0_point_heat_horizontal_rate_eq, j0_point_heat_horizontal_rate_eq]

end ECDLPv2.RamanujanHeatDescent
