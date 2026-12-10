import Mathlib

/-!
# L137: three-point Fay/Weierstrass product descent

Analytic source: Gui--Li--Tang, *Contact Term Algebras and Dijkgraaf's
Master Equation*, Appendix A, Lemmas A.4--A.5 and Proposition A.6(1),
arXiv:2506.13194, pp. 32--33.

Set A = u-w, B = w-v, C = u-v = A+B.  The paper's product formula is

  P(A) P(B) = 2πi ∂τ P(C)
    + (P(-A)+P(B)) P(C)
    + (ζ(-A)-ζ(B)) P'(C).

Using P even, ζ odd, the heat equation, and the zeta addition formula,
its right-hand side becomes

  (1/2) P''(C) - P(C)^2 + (P(A)+P(B))P(C)
    + λ P'(C),

where λ = (y-t)/(x-s) is the chord slope for the points represented by
A and B.  Write

  P(A)=x+a, P(B)=s+a, P(C)=r+a,
  P'(C)=2v, P''(C)=6r^2-g₂/2.

The ordinary elliptic-curve addition law gives
  r = λ^2-x-s,  v = λ(x-r)-y.
The first theorem below proves the polynomial identity underlying that
addition law, using only the curve equations and the chord relation.  The
second theorem substitutes it into the descended Fay expression and shows
that the expression is exactly (x+a)(s+a).

This is a generic chart (x ≠ s); tangent/diagonal cases use the limiting
tangent law and are not silently included here.  This file formalizes the
algebraic descent, not the analytic heat equation, the zeta addition theorem,
or a lift from characteristic zero to secp256k1(F_p).
-/

namespace ECDLPv2.MultiPointFayDescent

/-- The usual chord addition law on y^2 = x^3 - (g₂/4)x - g₃/4
implies the polynomial relation needed after descending Proposition A.6. -/
theorem addition_product_reduction
    (x y s t slope r v g2 g3 : ℚ)
    (hCurveP : y ^ 2 = x ^ 3 - (g2 * x) / 4 - g3 / 4)
    (hCurveQ : t ^ 2 = s ^ 3 - (g2 * s) / 4 - g3 / 4)
    (hSlope : y - t = slope * (x - s))
    (hDistinctX : x ≠ s)
    (hAddX : r = slope ^ 2 - x - s)
    (hAddY : v = slope * (x - r) - y) :
    2 * r ^ 2 + (x + s) * r - g2 / 4 + 2 * slope * v = x * s := by
  have hcurveDiff :
      (x - s) * (x ^ 2 + x * s + s ^ 2 - g2 / 4) =
        (y - t) * (y + t) := by
    nlinarith [hCurveP, hCurveQ]
  have hmul :
      (x - s) *
        (x ^ 2 + x * s + s ^ 2 - g2 / 4 - slope * (y + t)) = 0 := by
    calc
      (x - s) *
          (x ^ 2 + x * s + s ^ 2 - g2 / 4 - slope * (y + t))
          = (x - s) * (x ^ 2 + x * s + s ^ 2 - g2 / 4)
              - (x - s) * (slope * (y + t)) := by ring
      _ = (y - t) * (y + t) - (x - s) * (slope * (y + t)) := by
            rw [hcurveDiff]
      _ = 0 := by
            rw [hSlope]
            ring
  have hinner :
      x ^ 2 + x * s + s ^ 2 - g2 / 4 - slope * (y + t) = 0 := by
    rcases mul_eq_zero.mp hmul with hleft | hright
    · exact False.elim (hDistinctX (sub_eq_zero.mp hleft))
    · exact hright
  have ht : t = y - slope * (x - s) := by
    linarith [hSlope]
  calc
    2 * r ^ 2 + (x + s) * r - g2 / 4 + 2 * slope * v
        = x * s +
            (x ^ 2 + x * s + s ^ 2 - g2 / 4 - slope * (y + t)) := by
              rw [hAddY, hAddX, ht]
              ring
    _ = x * s := by
          rw [hinner]
          ring

/-- After applying the heat identity and the zeta addition formula, the
three-point Fay product expression is just the product of the two existing
Weierstrass x-coordinates, with the common modular shift restored. -/
theorem descended_fay_identity_reduces_to_product
    (x s r slope v a g2 : ℚ)
    (hAddition :
      2 * r ^ 2 + (x + s) * r - g2 / 4 + 2 * slope * v = x * s) :
    (x + a) * (s + a) =
      (6 * r ^ 2 - g2 / 2) / 2 - (r + a) ^ 2
        + ((x + a) + (s + a)) * (r + a) + 2 * slope * v := by
  calc
    (x + a) * (s + a) = x * s + a * (x + s) + a ^ 2 := by ring
    _ = (2 * r ^ 2 + (x + s) * r - g2 / 4 + 2 * slope * v)
          + a * (x + s) + a ^ 2 := by rw [← hAddition]
    _ = (6 * r ^ 2 - g2 / 2) / 2 - (r + a) ^ 2
          + ((x + a) + (s + a)) * (r + a) + 2 * slope * v := by ring

/-- The descended product contains no residual dependence on the modular
shift `a`: subtracting its explicit terms leaves the ordinary product `x*s`. -/
theorem modular_shift_cancels_from_residual
    (x s r slope v a g2 : ℚ)
    (hAddition :
      2 * r ^ 2 + (x + s) * r - g2 / 4 + 2 * slope * v = x * s) :
    ((6 * r ^ 2 - g2 / 2) / 2 - (r + a) ^ 2
        + ((x + a) + (s + a)) * (r + a) + 2 * slope * v)
      - a * (x + s) - a ^ 2 = x * s := by
  rw [← hAddition]
  ring

end ECDLPv2.MultiPointFayDescent
