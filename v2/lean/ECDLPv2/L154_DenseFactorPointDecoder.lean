import ECDLPv2.L153_SecpValidSlotIndex

/-!
# L154-A: materialize dense factor labels as actual affine factor-base points.

L153 supplies a constructive dense index for the valid signed slots.  This
module turns each such slot into a genuine nonzero point on the exact short
curve used by L148.  The decoder reuses L151's deterministic square-root
routine; nonsingularity is used only to build the erased proof field of the
Mathlib affine point.  No finite enumeration or classical choice is used.

This is the forward materialization layer.  The reverse point-to-dense-label
encoder and its two-sided equivalence are separate follow-up obligations.
-/

namespace ECDLPv2.L154

open WeierstrassCurve WeierstrassCurve.Affine

variable {p : Nat} [Fact p.Prime]

/-- Keep the affine carrier definitionally identical to the one fixed by L148. -/
/-- Match L148's canonical ZMod ring structure without pulling in Field-only
    proof dependencies merely to form an affine point. -/
local instance instL154ZModCommRing : CommRing (ZMod p) :=
  ZMod.commRing p

/-- The exact factor-point subtype used by L148's five-factor decomposition. -/
abbrev FactorPoint (a b : Nat) :=
  ECDLPv2.L148.FactorPoint (p := p) a b

/-- Decode one rectangular signed slot directly into a real affine factor-base
point.  The root is computed by L151.  The subtype proof records both that
this is not the point at infinity and that its x-coordinate lies in L148's
factor-base box.  `hB` identifies the slot-box width with the exact L109 bound.
-/
def slotToFactorPoint (a b B : Nat)
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hB : B = ECDLPv2.L148.boxBound p)
    (i : Fin (2 * B)) : Option (FactorPoint (p := p) a b) := by
  let x : ZMod p := (ECDLPv2.L152.slotX B i : ZMod p)
  let z : ZMod p := ECDLPv2.L152.curveRhs p a b x
  exact (ECDLPv2.L151.decodeRoot p z (ECDLPv2.L152.slotSign B i)).map
    (fun (r : {y : ZMod p // y.val ^ 2 % p = z.val ∧
      ECDLPv2.L151.highYBit p y = ECDLPv2.L152.slotSign B i}) =>
      let hcurve : r.val ^ 2 = ECDLPv2.L152.curveRhs p a b x := by
        have hr := (ECDLPv2.L151.square_mod_iff p r.val z).1 r.property.1
        simpa [z] using hr
      -- Work directly with the generic CommRing-level Weierstrass criterion.
      -- L43.shortW_nonsing is stated under [Field], which needlessly imports
      -- the prime-field inverse instance into this otherwise executable path.
      let W : WeierstrassCurve (ZMod p) :=
        ECDLPv2.L148.shortCurve p a b
      have hWDelta : W.Δ = -16 * ECDLP.L43.disc
          (a : ZMod p) (b : ZMod p) := by
        simp only [W, ECDLPv2.L148.shortCurve, WeierstrassCurve.Δ,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈,
          ECDLP.L43.disc]
        ring
      have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
      have h16 : (-16 : ZMod p) ≠ 0 := by
        have h16' : (16 : ZMod p) ≠ 0 := by
          rw [show (16 : ZMod p) = (2 : ZMod p) ^ 4 by norm_num]
          exact pow_ne_zero 4 h2
        exact neg_ne_zero.mpr h16'
      have hWDeltaNe : W.Δ ≠ 0 := by
        rw [hWDelta]
        exact mul_ne_zero h16 hdisc
      have hEq : W.toAffine.Equation x r.val := by
        rw [W.toAffine.equation_iff]
        simpa [W, ECDLPv2.L148.shortCurve,
          ECDLPv2.L152.curveRhs] using hcurve
      let hN : W.toAffine.Nonsingular x r.val :=
        (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hWDeltaNe).1 hEq
      let P : (ECDLPv2.L148.shortCurve p a b).toAffine.Point :=
        Point.some x r.val hN
      have hxval : x.val < B := by
        dsimp [x]
        rw [ZMod.val_natCast]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _)
          (ECDLPv2.L152.slotX_lt B i)
      have hxbox : x.val < ECDLPv2.L148.boxBound p := by
        simpa [hB] using hxval
      (⟨P, ⟨Point.some_ne_zero hN, by
        simpa [P, ECDLP.L43.xco] using hxbox⟩⟩ :
        FactorPoint (p := p) a b))

/-- Slot decoding and point materialization accept exactly the same slots.
This is the key interface that lets L153's dense labels drive actual points. -/
theorem slotToFactorPoint_isSome (a b B : Nat)
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hB : B = ECDLPv2.L148.boxBound p)
    (i : Fin (2 * B)) :
    (slotToFactorPoint a b B hchar hdisc hB i).isSome =
      (ECDLPv2.L152.decodeSlot p a b B i).isSome := by
  simp only [slotToFactorPoint, ECDLPv2.L152.decodeSlot,
    Option.isSome_map]

/-- Materialize a dense L153 label as an actual nonzero affine factor-base
point.  The only extraction is from an `Option` already certified successful
by `denseSlot_valid`; it does not enumerate the ambient curve. -/
def denseFactorPoint (a b B : Nat)
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hB : B = ECDLPv2.L148.boxBound p)
    (j : Fin (ECDLPv2.L153.validSlotValues p a b B).length) :
    FactorPoint (p := p) a b := by
  let i := ECDLPv2.L153.denseSlot p a b B j
  have hvalid :
      (slotToFactorPoint a b B hchar hdisc hB i).isSome = true := by
    rw [slotToFactorPoint_isSome a b B hchar hdisc hB i]
    exact ECDLPv2.L153.denseSlot_valid p a b B j
  exact ECDLPv2.L153.getSome
    (slotToFactorPoint a b B hchar hdisc hB i) hvalid

/-- Every materialized dense label is a nonzero point in the factor base.
This theorem exposes the subtype certificate without reopening the decoder. -/
theorem denseFactorPoint_mem (a b B : Nat)
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hB : B = ECDLPv2.L148.boxBound p)
    (j : Fin (ECDLPv2.L153.validSlotValues p a b B).length) :
    (denseFactorPoint a b B hchar hdisc hB j).val ≠ 0 ∧
      (ECDLP.L43.xco (ECDLPv2.L148.shortCurve p a b).toAffine
        (denseFactorPoint a b B hchar hdisc hB j).val).val <
          ECDLPv2.L148.boxBound p :=
  (denseFactorPoint a b B hchar hdisc hB j).property

end ECDLPv2.L154

#print axioms ECDLPv2.L154.slotToFactorPoint
#print axioms ECDLPv2.L154.slotToFactorPoint_isSome
#print axioms ECDLPv2.L154.denseFactorPoint
#print axioms ECDLPv2.L154.denseFactorPoint_mem
