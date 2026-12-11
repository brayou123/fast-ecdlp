import ECDLPv2.L151_SecpFactorBaseRoot

/-!
# L152: deterministic decoding of a dense (x, sign) slot to curve coordinates.

L150 maps each fixed-width x/sign block into `Fin (2 * B)`.  This module
interprets that slot as `x = slot / 2` and the low bit as the L109 y-sign,
then delegates the square-root step to L151.  The executable decoder uses
only the ring operations on `ZMod p`; primality and nonsingularity are used
only by the correctness bridge below.

A successful output carries both the modular curve-equation certificate and
the exact L109 sign certificate.  This module does not yet claim a dense
indexing of only the valid slots or the five-factor L119 oracle.
-/

namespace ECDLPv2.L152

open WeierstrassCurve WeierstrassCurve.Affine

/-- The x-coordinate encoded by a slot `2*x + sign`. -/
def slotX (B : Nat) (i : Fin (2 * B)) : Nat := i.val / 2

/-- The L109 sign bit is stored in the least significant bit of the slot. -/
def slotSign (B : Nat) (i : Fin (2 * B)) : Bool :=
  decide (i.val % 2 = 1)

/-- Right-hand side of the short curve equation `y^2 = x^3 + a*x + b`. -/
def curveRhs (p a b : Nat) (x : ZMod p) : ZMod p :=
  x ^ 3 + (a : ZMod p) * x + (b : ZMod p)

/-- A decoded slot is certified to satisfy the modular curve equation and
    to carry exactly the requested L109 high-y bit. -/
abbrev SlotCertificate (p a b B : Nat) (i : Fin (2 * B)) :=
  {xy : ZMod p × ZMod p //
    xy.2.val ^ 2 % p = (curveRhs p a b xy.1).val ∧
      ECDLPv2.L151.highYBit p xy.2 = slotSign B i}

/-- Interpret one dense slot and decode its y-coordinate.  Invalid slots
    (those for which the requested signed square root does not exist) return
    `none`.  This definition has no prime-field, finite-enumeration, or
    classical-choice parameter. -/
def decodeSlot (p a b B : Nat) (i : Fin (2 * B)) :
    Option (SlotCertificate p a b B i) := by
  let x : ZMod p := (slotX B i : ZMod p)
  let z : ZMod p := curveRhs p a b x
  exact (ECDLPv2.L151.decodeRoot p z (slotSign B i)).map fun r =>
    ⟨(x, r.val), by simpa [z] using r.property⟩

/-- The x-coordinate of every slot is inside its `B`-sized box. -/
theorem slotX_lt (B : Nat) (i : Fin (2 * B)) : slotX B i < B := by
  unfold slotX
  omega

/-- The natural-number x/sign constructor from L150 is inverted by `slotX`. -/
theorem slotX_factorCode (p B x y : Nat) (hx : x < B) :
    slotX B (ECDLPv2.L150.factorCode p B x y hx) = x := by
  unfold slotX ECDLPv2.L150.factorCode
  by_cases hs : (p - 1) / 2 < y
  · simp [hs]
    rw [Nat.div_eq_iff (by decide : 0 < 2)]
    constructor <;> omega
  · simp [hs]

/-- The natural-number x/sign constructor from L150 is inverted by
    `slotSign`. -/
theorem slotSign_factorCode (p B x y : Nat) (hx : x < B) :
    slotSign B (ECDLPv2.L150.factorCode p B x y hx) =
      decide ((p - 1) / 2 < y) := by
  unfold slotSign ECDLPv2.L150.factorCode
  by_cases hs : (p - 1) / 2 < y <;> simp [hs]

/-- Completeness of slot decoding: any actual root with the sign carried by
    the slot is recovered exactly. -/
theorem decodeSlot_complete (p a b B : Nat) [Fact p.Prime]
    (hp4 : p % 4 = 3) (i : Fin (2 * B)) (y : ZMod p)
    (hy : y ^ 2 = curveRhs p a b (slotX B i : ZMod p))
    (hbit : ECDLPv2.L151.highYBit p y = slotSign B i) :
    decodeSlot p a b B i =
      some ⟨(((slotX B i : Nat) : ZMod p), y),
        (ECDLPv2.L151.square_mod_iff p y
          (curveRhs p a b (slotX B i : ZMod p))).2 hy,
        hbit⟩ := by
  simp [decodeSlot, ECDLPv2.L151.decodeRoot_complete p hp4 (slotSign B i) hy hbit]

/-- End-to-end round trip from L150's `(x, sign)` code to the same field
    coordinates, whenever those coordinates lie on the curve. -/
theorem decodeSlot_factorCode (p a b B : Nat) [Fact p.Prime]
    (hp4 : p % 4 = 3) (x y : ZMod p) (hx : x.val < B)
    (hy : y ^ 2 = curveRhs p a b x) :
    decodeSlot p a b B
      (ECDLPv2.L150.factorCode p B x.val y.val hx) =
      some ⟨(x, y),
        (ECDLPv2.L151.square_mod_iff p y (curveRhs p a b x)).2 hy,
        by
          change decide ((p - 1) / 2 < y.val) =
            slotSign B (ECDLPv2.L150.factorCode p B x.val y.val hx)
          exact (slotSign_factorCode p B x.val y.val hx).symm⟩ := by
  have hslotX := slotX_factorCode p B x.val y.val hx
  have hslotSign := slotSign_factorCode p B x.val y.val hx
  have hxCast :
      (slotX B (ECDLPv2.L150.factorCode p B x.val y.val hx) : ZMod p) = x := by
    rw [hslotX, ZMod.natCast_zmod_val]
  have hbit : ECDLPv2.L151.highYBit p y =
      slotSign B (ECDLPv2.L150.factorCode p B x.val y.val hx) := by
    rw [hslotSign]
    rfl
  have hy' : y ^ 2 = curveRhs p a b
      (slotX B (ECDLPv2.L150.factorCode p B x.val y.val hx) : ZMod p) := by
    simpa [hxCast] using hy
  rw [decodeSlot_complete p a b B hp4
    (ECDLPv2.L150.factorCode p B x.val y.val hx) y hy' hbit]
  simp [hxCast]

/-- Every certified coordinate pair is an actual nonzero affine point on
    the nonsingular short Weierstrass curve.  This is a proof-level bridge;
    it does not alter the executable `decodeSlot` definition. -/
theorem certificate_to_point (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (i : Fin (2 * B)) (q : SlotCertificate p a b B i) :
    ∃ hN : (ECDLP.L43.shortW (a : ZMod p) (b : ZMod p)).Nonsingular
        q.val.1 q.val.2,
      Point.some q.val.1 q.val.2 hN ≠ 0 := by
  have hcurve : q.val.2 ^ 2 = curveRhs p a b q.val.1 :=
    (ECDLPv2.L151.square_mod_iff p q.val.2
      (curveRhs p a b q.val.1)).1 q.property.1
  have hN : (ECDLP.L43.shortW (a : ZMod p) (b : ZMod p)).Nonsingular
      q.val.1 q.val.2 :=
    (ECDLP.L43.shortW_nonsing hchar (a : ZMod p) (b : ZMod p)
      hdisc q.val.1 q.val.2).2 (by simpa [curveRhs] using hcurve)
  exact ⟨hN, Point.some_ne_zero hN⟩

end ECDLPv2.L152
