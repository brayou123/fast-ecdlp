import ECDLPv2.L152_SecpFactorSlotDecoder

/-!
# L153: deterministic dense indexing of the valid L152 slots.

L152 gives a partial decoder on the rectangular slot space `Fin (2 * B)`.
This module filters that space in its natural order, retaining exactly the
slots whose coordinate decoder succeeds.  The resulting list is duplicate
free, and its `Fin length` indices are a constructive dense label space.

The ranking operation searches a list of natural slot values, so it does not
need a classical equality instance for `Fin`.  The reverse map constructs a
bounded `Fin` directly from the selected natural value.  The bijection with
L148's `FactorPoint` subtype and the five-block group-sum parser remain later
obligations.
-/

namespace ECDLPv2.L153

/-- Executable validity test for one rectangular L152 slot. -/
def slotIsValid (p a b B : Nat) (i : Fin (2 * B)) : Bool :=
  (ECDLPv2.L152.decodeSlot p a b B i).isSome

/-- All valid slots, in increasing order, with invalid slots removed. -/
def validSlots (p a b B : Nat) : List (Fin (2 * B)) :=
  (List.finRange (2 * B)).filter (slotIsValid p a b B)

/-- Membership in the dense list is exactly successful L152 decoding. -/
theorem mem_validSlots (p a b B : Nat) (i : Fin (2 * B)) :
    i ∈ validSlots p a b B ↔
      (ECDLPv2.L152.decodeSlot p a b B i).isSome = true := by
  simp [validSlots, slotIsValid]

/-- Filtering preserves the duplicate-free order of `finRange`. -/
theorem validSlots_nodup (p a b B : Nat) :
    (validSlots p a b B).Nodup := by
  unfold validSlots
  exact (List.nodup_finRange (2 * B)).filter _

/-- Natural-number projection of the valid slots. -/
def validSlotValues (p a b B : Nat) : List Nat :=
  (validSlots p a b B).map Fin.val

/-- Membership in the projected value list is exactly successful decoding. -/
theorem mem_validSlotValues (p a b B : Nat) (i : Fin (2 * B)) :
    i.val ∈ validSlotValues p a b B ↔
      (ECDLPv2.L152.decodeSlot p a b B i).isSome = true := by
  change i.val ∈ (validSlots p a b B).map Fin.val ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, hji⟩
    have hji' : j = i := Fin.ext hji
    rw [hji'] at hj
    exact (mem_validSlots p a b B i).1 hj
  · intro hvalid
    exact ⟨i, (mem_validSlots p a b B i).2 hvalid, rfl⟩

/-- The projected value list remains duplicate-free because `Fin.val` is
    injective. -/
theorem validSlotValues_nodup (p a b B : Nat) :
    (validSlotValues p a b B).Nodup := by
  change ((validSlots p a b B).map Fin.val).Nodup
  exact (validSlots_nodup p a b B).map (by
    intro x y hxy
    exact Fin.ext hxy)

/-- Recover a rectangular slot from the natural value at dense position `j`.
    Membership in the mapped list supplies its bound by `2 * B`; only this
    proof is erased at runtime, so the returned value is a direct list lookup. -/
def denseSlot (p a b B : Nat)
    (j : Fin (validSlotValues p a b B).length) : Fin (2 * B) :=
  ⟨(validSlotValues p a b B).get j, by
    have hmem : (validSlotValues p a b B).get j ∈ validSlotValues p a b B :=
      List.get_mem _ _
    rcases List.mem_map.mp hmem with ⟨i, hi, hvalue⟩
    exact hvalue ▸ i.isLt⟩

/-- The value of the recovered slot is definitionally the selected Nat. -/
theorem denseSlot_value (p a b B : Nat)
    (j : Fin (validSlotValues p a b B).length) :
    (denseSlot p a b B j).val = (validSlotValues p a b B).get j := by
  rfl

/-- Convert a successful rectangular slot into its dense `Fin length` label.
    The `idxOf` search is over natural values, so this definition is executable. -/
def denseIndex (p a b B : Nat) (i : Fin (2 * B))
    (hvalid : (ECDLPv2.L152.decodeSlot p a b B i).isSome = true) :
    Fin (validSlotValues p a b B).length :=
  ⟨(validSlotValues p a b B).idxOf i.val,
    List.idxOf_lt_length_of_mem ((mem_validSlotValues p a b B i).2 hvalid)⟩

/-- Every dense label recovers a slot whose L152 decoder succeeds. -/
theorem denseSlot_valid (p a b B : Nat)
    (j : Fin (validSlotValues p a b B).length) :
    (ECDLPv2.L152.decodeSlot p a b B (denseSlot p a b B j)).isSome = true := by
  have hmem : (denseSlot p a b B j).val ∈ validSlotValues p a b B := by
    change (validSlotValues p a b B).get j ∈ validSlotValues p a b B
    exact List.get_mem _ _
  exact (mem_validSlotValues p a b B (denseSlot p a b B j)).1 hmem

/-- Ranking the slot at a dense position returns that same dense position. -/
theorem denseIndex_denseSlot (p a b B : Nat)
    (j : Fin (validSlotValues p a b B).length) :
    denseIndex p a b B (denseSlot p a b B j) (denseSlot_valid p a b B j) = j := by
  apply Fin.ext
  change (validSlotValues p a b B).idxOf (denseSlot p a b B j).val = j.val
  rw [denseSlot_value]
  exact List.get_idxOf (validSlotValues_nodup p a b B) j

/-- A valid rectangular slot is recovered from its dense rank. -/
theorem denseSlot_denseIndex (p a b B : Nat) (i : Fin (2 * B))
    (hvalid : (ECDLPv2.L152.decodeSlot p a b B i).isSome = true) :
    denseSlot p a b B (denseIndex p a b B i hvalid) = i := by
  have hmem : i.val ∈ validSlotValues p a b B :=
    (mem_validSlotValues p a b B i).2 hvalid
  have hlt : (validSlotValues p a b B).idxOf i.val <
      (validSlotValues p a b B).length :=
    List.idxOf_lt_length_of_mem hmem
  have hindex : denseIndex p a b B i hvalid =
      ⟨(validSlotValues p a b B).idxOf i.val, hlt⟩ := by
    apply Fin.ext
    rfl
  rw [hindex]
  apply Fin.ext
  change (validSlotValues p a b B).get
    ⟨(validSlotValues p a b B).idxOf i.val, hlt⟩ = i.val
  exact List.idxOf_get hlt

end ECDLPv2.L153
