import ECDLPv2.L153_SecpValidSlotIndex

/-!
# L154: executable materialization of dense factor-base coordinate records.

L153 enumerates the valid signed slots in a deterministic dense order.  This
module turns each dense position into explicit field coordinates, an exact
modular curve-equation certificate, the factor-base x-bound, and the encoded
high-y sign bit.

Important representation boundary: this executable object is deliberately
not `L148.FactorPoint`.  That older subtype uses Mathlib's `Affine.Point`,
whose `Nonsingular` proof interface in Mathlib 4.35 depends on noncomputable
partial-derivative polynomial definitions.  The computational decoder must
not inherit that classical dependency.  A conversion to Mathlib's point type,
if needed by a proof-only bridge, belongs in a separate noncomputable layer.
-/

namespace ECDLPv2.L154

variable {p : Nat} [Fact p.Prime]

/-- Use ZMod's canonical commutative-ring parent. -/
local instance instL154ZModCommRing : CommRing (ZMod p) :=
  ZMod.commRing p

/-- Executable affine-coordinate data for one factor-base point.

`curveSquare` is the exact natural modular certificate for
`y^2 = x^3 + a*x + b`; `xBound` records membership in L148's box; and
`signCert` records the L109 high-y convention.  This representation has no
Mathlib nonsingularity proof field and requires no classical point choice.
-/
structure FactorPointData (a b : Nat) where
  x : ZMod p
  y : ZMod p
  xBound : x.val < ECDLPv2.L148.boxBound p
  curveSquare :
    y.val ^ 2 % p = (ECDLPv2.L152.curveRhs p a b x).val
  sign : Bool
  signCert : ECDLPv2.L151.highYBit p y = sign

/-- The executable factor-point record used by this module.  It is intentionally
separate from the proof-oriented `ECDLPv2.L148.FactorPoint` subtype. -/
abbrev FactorPoint (a b : Nat) :=
  FactorPointData (p := p) a b

/-- Decode one rectangular signed slot into certified factor-base coordinates.
Invalid slots return `none`; successful slots carry the root, box, and sign
certificates directly.  `hB` identifies the slot width with L148's bound.
-/
def slotToFactorPoint (a b B : Nat)
    (hB : B = ECDLPv2.L148.boxBound p)
    (i : Fin (2 * B)) : Option (FactorPoint (p := p) a b) := by
  let x : ZMod p := (ECDLPv2.L152.slotX B i : ZMod p)
  let z : ZMod p := ECDLPv2.L152.curveRhs p a b x
  exact (ECDLPv2.L151.decodeRoot p z (ECDLPv2.L152.slotSign B i)).map
    (fun (r : {y : ZMod p //
      y.val ^ 2 % p = z.val ∧
      ECDLPv2.L151.highYBit p y = ECDLPv2.L152.slotSign B i}) =>
      let y : ZMod p := r.val
      have hxval : x.val < B := by
        dsimp [x]
        rw [ZMod.val_natCast]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _)
          (ECDLPv2.L152.slotX_lt B i)
      have hxbox : x.val < ECDLPv2.L148.boxBound p := by
        simpa [hB] using hxval
      have hcurve :
          y.val ^ 2 % p = (ECDLPv2.L152.curveRhs p a b x).val := by
        simpa [y, z] using r.property.1
      ⟨x, y, hxbox, hcurve, ECDLPv2.L152.slotSign B i,
        r.property.2⟩)

/-- Coordinate materialization and L152 slot decoding accept exactly the same
slots. -/
theorem slotToFactorPoint_isSome (a b B : Nat)
    (hB : B = ECDLPv2.L148.boxBound p)
    (i : Fin (2 * B)) :
    (slotToFactorPoint a b B hB i).isSome =
      (ECDLPv2.L152.decodeSlot p a b B i).isSome := by
  simp only [slotToFactorPoint, ECDLPv2.L152.decodeSlot,
    Option.isSome_map]

/-- Materialize a dense L153 index as executable factor-point coordinate data.
The successful option extraction is justified by `denseSlot_valid`; no
finite enumeration of Mathlib affine points is involved. -/
def denseFactorPoint (a b B : Nat)
    (hB : B = ECDLPv2.L148.boxBound p)
    (j : Fin (ECDLPv2.L153.validSlotValues p a b B).length) :
    FactorPoint (p := p) a b := by
  let i := ECDLPv2.L153.denseSlot p a b B j
  have hvalid :
      (slotToFactorPoint a b B hB i).isSome = true := by
    rw [slotToFactorPoint_isSome a b B hB i]
    exact ECDLPv2.L153.denseSlot_valid p a b B j
  exact ECDLPv2.L153.getSome
    (slotToFactorPoint a b B hB i) hvalid

/-- Every dense coordinate record carries the factor-base bound, curve-square
certificate, and exact L109 sign certificate. -/
theorem denseFactorPoint_mem (a b B : Nat)
    (hB : B = ECDLPv2.L148.boxBound p)
    (j : Fin (ECDLPv2.L153.validSlotValues p a b B).length) :
    let q := denseFactorPoint a b B hB j
    q.x.val < ECDLPv2.L148.boxBound p ∧
      q.y.val ^ 2 % p = (ECDLPv2.L152.curveRhs p a b q.x).val ∧
      ECDLPv2.L151.highYBit p q.y = q.sign := by
  exact ⟨(denseFactorPoint a b B hB j).xBound,
    (denseFactorPoint a b B hB j).curveSquare,
    (denseFactorPoint a b B hB j).signCert⟩

end ECDLPv2.L154

#print axioms ECDLPv2.L154.slotToFactorPoint
#print axioms ECDLPv2.L154.slotToFactorPoint_isSome
#print axioms ECDLPv2.L154.denseFactorPoint
#print axioms ECDLPv2.L154.denseFactorPoint_mem
