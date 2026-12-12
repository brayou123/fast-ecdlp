import ECDLPv2.L150_CodedFactorBaseOracle
import ECDLPv2.L152_SecpFactorSlotDecoder

/-!
# L155: padded direct-slot labels for the five-point factor base

The L109 encoding already gives every signed x-coordinate a direct label in
`Fin (2 * B)`.  There is no mathematical need to rank the valid labels into a
compact `Fin f` before using the abstract L119 interface: `RoundSpecW` only
requires a total map `FB : Fin f -> G`, and its soundness hypothesis only
quantifies over labels actually returned by the oracle.

We therefore use the full rectangular slot space.  A valid slot decodes to
its affine curve point; an invalid slot is padded with the group identity.
The oracle must reject invalid slots, so the padding is never interpreted as
a factor in an accepted decomposition.  The padded dimension is exactly `f_pad = 2 * B`, so it has the same
`p^(1/5)` scale as `B`.  It is NOT universally within a constant factor of
the actual number of valid factor-base points.  On models where the coverage
bound gives `f_actual > B / 2`, however, `f_pad < 4 * f_actual`.  The
`validSlots` scan and `findIndexCert` rank search disappear from the
point-label path; the downstream L119 bounds must use `f_pad` explicitly.

This module proves the representation bridge only.  It does NOT yet prove
that the repeated L109 prefix-count calls and the final bit-string parser form
a complete executable L119 oracle with a proved p^{o(1)} total cost.
-/

namespace ECDLPv2.L155

open WeierstrassCurve WeierstrassCurve.Affine

/-- The affine point type used by L148 for the curve `y^2 = x^3 + a*x + b`. -/
abbrev CurvePoint (p a b : Nat) [Fact p.Prime] :=
  (ECDLPv2.L148.shortCurve p a b).toAffine.Point

/-- Turn certified curve coordinates into the corresponding affine point.
The nonsingularity proof is constructed directly from the short-Weierstrass
equation; no finite enumeration or choice of a point is involved. -/
def rootPoint (p a b : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (x y : ZMod p)
    (hy : y ^ 2 = ECDLPv2.L152.curveRhs p a b x) :
    CurvePoint p a b := by
  have hN : (ECDLPv2.L148.shortCurve p a b).toAffine.Nonsingular x y := by
    change (ECDLP.L43.shortW (a : ZMod p) (b : ZMod p)).Nonsingular x y
    exact (ECDLP.L43.shortW_nonsing hchar (a : ZMod p) (b : ZMod p)
      hdisc x y).2 (by simpa [ECDLPv2.L152.curveRhs] using hy)
  exact Point.some x y hN

/-- Convert one L152 certificate to a point, using only the certificate's
coordinates and modular curve-equation proof. -/
def rootPointOfCert (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (i : Fin (2 * B))
    (c : ECDLPv2.L152.SlotCertificate p a b B i) : CurvePoint p a b :=
  rootPoint p a b hchar hdisc c.val.1 c.val.2
    ((ECDLPv2.L151.square_mod_iff p c.val.2
      (ECDLPv2.L152.curveRhs p a b c.val.1)).1 c.property.1)

/-- Direct partial decoder from a signed rectangular slot to a genuine curve
point.  Invalid slots remain `none`. -/
def decodedPoint (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (i : Fin (2 * B)) : Option (CurvePoint p a b) :=
  (ECDLPv2.L152.decodeSlot p a b B i).map
    (fun c => rootPointOfCert p a b B hchar hdisc i c)

/-- Total padded L119 factor-base map.  Every valid slot maps to its actual
curve point; every invalid slot maps to the identity.  The ambient label
space is exactly the L109 signed-slot space `Fin (2 * B)`. -/
def paddedFactorBase (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0) :
    Fin (2 * B) → CurvePoint p a b :=
  fun i => Option.getD (decodedPoint p a b B hchar hdisc i) 0

/-- Invalid rectangular slots are mapped exactly to the group identity. -/
theorem paddedFactorBase_eq_zero_of_invalid
    (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (i : Fin (2 * B))
    (hinvalid : ECDLPv2.L152.decodeSlot p a b B i = none) :
    paddedFactorBase p a b B hchar hdisc i = 0 := by
  simp [paddedFactorBase, decodedPoint, hinvalid]

/-- A valid `(x, sign)` code is decoded directly to the requested point.
This is the local round-trip law used by the padded factor-base map. -/
theorem paddedFactorBase_factorCode
    (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hp4 : p % 4 = 3)
    (x y : ZMod p) (hx : x.val < B)
    (hy : y ^ 2 = ECDLPv2.L152.curveRhs p a b x) :
    paddedFactorBase p a b B hchar hdisc
      (ECDLPv2.L150.factorCode p B x.val y.val hx) =
        rootPoint p a b hchar hdisc x y hy := by
  unfold paddedFactorBase decodedPoint
  rw [ECDLPv2.L152.decodeSlot_factorCode p a b B hp4 x y hx hy]
  simp [rootPointOfCert, rootPoint]

/-- Direct slot of a point in the x-box.  The zero point receives an unused
placeholder slot; accepted factor-base decompositions exclude zero. -/
def pointSlotCode (p a b B : Nat) [Fact p.Prime]
    (hBpos : 0 < B) (P : CurvePoint p a b)
    (hx : (ECDLPv2.L148.affineX (ECDLPv2.L148.shortCurve p a b) P).val < B) :
    Fin (2 * B) := by
  cases P with
  | zero => exact ⟨0, by omega⟩
  | some x y _ =>
      exact ECDLPv2.L150.factorCode p B x.val y.val (by
        simpa [ECDLPv2.L148.affineX] using hx)

/-- A direct label for a genuine factor-base point decodes back to that
point.  This is the key inverse law that replaces the dense rank search. -/
theorem paddedFactorBase_pointSlotCode
    (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hp4 : p % 4 = 3) (hBpos : 0 < B)
    (P : CurvePoint p a b)
    (hP : P ≠ 0)
    (hx : (ECDLPv2.L148.affineX (ECDLPv2.L148.shortCurve p a b) P).val < B) :
    paddedFactorBase p a b B hchar hdisc
      (pointSlotCode p a b B hBpos P hx) = P := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hN =>
      have hx' : x.val < B := by
        simpa [ECDLPv2.L148.affineX] using hx
      have hN' : (ECDLP.L43.shortW (a : ZMod p) (b : ZMod p)).Nonsingular x y := by
        change (ECDLP.L43.shortW (a : ZMod p) (b : ZMod p)).Nonsingular x y at hN
        exact hN
      have hy0 : y ^ 2 = x ^ 3 + (a : ZMod p) * x + (b : ZMod p) :=
        (ECDLP.L43.shortW_nonsing hchar (a : ZMod p) (b : ZMod p)
          hdisc x y).1 hN'
      have hy : y ^ 2 = ECDLPv2.L152.curveRhs p a b x := by
        simpa [ECDLPv2.L152.curveRhs] using hy0
      have hcode :
          pointSlotCode p a b B hBpos (Point.some x y hN) hx =
            ECDLPv2.L150.factorCode p B x.val y.val hx' := by
        simp [pointSlotCode, ECDLPv2.L148.affineX, hx']
      rw [hcode]
      rw [paddedFactorBase_factorCode p a b B hchar hdisc hp4 x y hx' hy]
      rfl

/-- Every five-point decomposition by actual L109 factor-base points can be
relabeled directly in the padded slot space expected by L119.  In particular,
no `Fintype.card`, `Fintype.equivFin`, `validSlots`, or linear list search is
used to construct its labels. -/
theorem decomposition_to_padded_labels
    (p a b : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hp4 : p % 4 = 3)
    (hBpos : 0 < ECDLPv2.L148.boxBound p)
    (R : CurvePoint p a b)
    (P : Fin 5 → CurvePoint p a b)
    (hPoints : ∀ i,
      P i ≠ 0 ∧
      (ECDLPv2.L148.affineX (ECDLPv2.L148.shortCurve p a b) (P i)).val <
        ECDLPv2.L148.boxBound p)
    (hSum : ∑ i, P i = R) :
    ∃ t : Fin 5 → Fin (2 * ECDLPv2.L148.boxBound p),
      ∑ i, paddedFactorBase p a b (ECDLPv2.L148.boxBound p)
        hchar hdisc (t i) = R := by
  let B := ECDLPv2.L148.boxBound p
  let t : Fin 5 → Fin (2 * B) := fun i =>
    pointSlotCode p a b B hBpos (P i) (hPoints i).2
  refine ⟨t, ?_⟩
  calc
    (∑ i, paddedFactorBase p a b B hchar hdisc (t i)) = ∑ i, P i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact paddedFactorBase_pointSlotCode p a b B hchar hdisc hp4 hBpos
        (P i) (hPoints i).1 (hPoints i).2
    _ = R := hSum

/-- Convert an actual L46/Dec witness directly to the padded rectangular
slot labels.  This is the logical bridge from the generic decomposition
predicate to the direct `Fin (2 * B)` representation; it does not enumerate
the finite point subtype or call `Fintype.equivFin`. -/
theorem dec_to_padded_labels
    (p a b : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hp4 : p % 4 = 3)
    (hBpos : 0 < ECDLPv2.L148.boxBound p)
    (R : CurvePoint p a b)
    (P : Fin 5 → CurvePoint p a b)
    (hDec : P ∈ ECDLP.L46.Dec (ECDLPv2.L148.shortCurve p a b).toAffine
      (fun x : ZMod p => x.val < ECDLPv2.L148.boxBound p) 4 R) :
    ∃ t : Fin 5 → Fin (2 * ECDLPv2.L148.boxBound p),
      ∑ i, paddedFactorBase p a b (ECDLPv2.L148.boxBound p)
        hchar hdisc (t i) = R := by
  have hmem := (ECDLP.L46.mem_Dec
    (W := (ECDLPv2.L148.shortCurve p a b).toAffine)
    (fun x : ZMod p => x.val < ECDLPv2.L148.boxBound p) 4 R P).mp hDec
  have hPoints : ∀ i,
      P i ≠ 0 ∧
        (ECDLPv2.L148.affineX (ECDLPv2.L148.shortCurve p a b) (P i)).val <
          ECDLPv2.L148.boxBound p := by
    intro i
    have hi := hmem.1 i
    have hx : ECDLPv2.L148.affineX (ECDLPv2.L148.shortCurve p a b) (P i) =
        (ECDLP.L30.coord (ECDLPv2.L148.shortCurve p a b).toAffine (P i)).1 := by
      cases P i <;> rfl
    exact ⟨hi.1, by rw [hx]; exact hi.2⟩
  exact decomposition_to_padded_labels p a b hchar hdisc hp4 hBpos
    R P hPoints hmem.2.2

/-- A positive concrete L109 five-point count yields direct padded labels.
This is an existence theorem, not yet an executable `Orc`: the witness from
L148 is still proof-level and the repeated count queries still need a total
machine-cost composition proof. -/
theorem count_positive_to_padded_labels
    (p a b : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hp4 : p % 4 = 3)
    (hBpos : 0 < ECDLPv2.L148.boxBound p)
    (R : CurvePoint p a b) (hR : R ≠ 0)
    (hCount : 0 < ECDLP109.count 5
      (ECDLPv2.L148.targetInst (p := p) a b R)) :
    ∃ t : Fin 5 → Fin (2 * ECDLPv2.L148.boxBound p),
      ∑ i, paddedFactorBase p a b (ECDLPv2.L148.boxBound p)
        hchar hdisc (t i) = R := by
  obtain ⟨P, hDec⟩ := ECDLPv2.L148.count_positive_to_Dec
    (p := p) a b R hR hCount
  exact dec_to_padded_labels p a b hchar hdisc hp4 hBpos R P hDec

end ECDLPv2.L155

#print axioms ECDLPv2.L155.rootPoint
#print axioms ECDLPv2.L155.decodedPoint
#print axioms ECDLPv2.L155.paddedFactorBase
#print axioms ECDLPv2.L155.paddedFactorBase_eq_zero_of_invalid
#print axioms ECDLPv2.L155.pointSlotCode
#print axioms ECDLPv2.L155.paddedFactorBase_pointSlotCode
#print axioms ECDLPv2.L155.decomposition_to_padded_labels
#print axioms ECDLPv2.L155.dec_to_padded_labels
#print axioms ECDLPv2.L155.count_positive_to_padded_labels
