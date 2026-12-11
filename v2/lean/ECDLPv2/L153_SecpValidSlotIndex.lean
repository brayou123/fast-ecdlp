import ECDLPv2.L152_SecpFactorSlotDecoder

/-!
# L153: deterministic dense indexing of the valid L152 slots.

L152 gives a partial decoder on the rectangular slot space `Fin (2 * B)`.
This module filters that space in its natural order, retaining exactly the
slots whose coordinate decoder succeeds.  The resulting list is duplicate
free, and its `Fin length` indices are a constructive dense label space.

The construction uses only `List.finRange`, Boolean filtering, and `idxOf`.
It does not use `Fintype.equivFin`, `Classical.choose`, or a noncomputable
finite enumeration.  It is deliberately the first indexing layer: the
bijection with L148's `FactorPoint` subtype and the five-block group-sum
parser remain subsequent obligations.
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

/-- Convert a successful rectangular slot into its dense `Fin length` label. -/
def denseIndex (p a b B : Nat) (i : Fin (2 * B))
    (hvalid : (ECDLPv2.L152.decodeSlot p a b B i).isSome = true) :
    Fin (validSlots p a b B).length :=
  ⟨(validSlots p a b B).idxOf i,
    List.idxOf_lt_length_of_mem ((mem_validSlots p a b B i).2 hvalid)⟩

/-- Recover the rectangular slot represented by a dense label. -/
def denseSlot (p a b B : Nat) (j : Fin (validSlots p a b B).length) :
    Fin (2 * B) :=
  (validSlots p a b B).get j

/-- Every dense label recovers a slot whose L152 decoder succeeds. -/
theorem denseSlot_valid (p a b B : Nat)
    (j : Fin (validSlots p a b B).length) :
    (ECDLPv2.L152.decodeSlot p a b B (denseSlot p a b B j)).isSome = true := by
  exact (mem_validSlots p a b B (denseSlot p a b B j)).1
    (List.get_mem _ _)

/-- Ranking the slot at a dense position returns that same dense position. -/
theorem denseIndex_denseSlot (p a b B : Nat)
    (j : Fin (validSlots p a b B).length) :
    denseIndex p a b B (denseSlot p a b B j) (denseSlot_valid p a b B j) = j := by
  apply Fin.ext
  change (validSlots p a b B).idxOf
    ((validSlots p a b B).get j) = j.val
  rw [List.get_eq_getElem?, List.getElem?_eq_getElem j.isLt]
  exact (validSlots_nodup p a b B).idxOf_getElem j j.isLt

/-- A valid rectangular slot is recovered from its dense rank. -/
theorem denseSlot_denseIndex (p a b B : Nat) (i : Fin (2 * B))
    (hvalid : (ECDLPv2.L152.decodeSlot p a b B i).isSome = true) :
    denseSlot p a b B (denseIndex p a b B i hvalid) = i := by
  have hmem : i ∈ validSlots p a b B :=
    (mem_validSlots p a b B i).2 hvalid
  have hlt : (validSlots p a b B).idxOf i <
      (validSlots p a b B).length :=
    List.idxOf_lt_length_of_mem hmem
  change (validSlots p a b B).get
    ⟨(validSlots p a b B).idxOf i, hlt⟩ = i
  exact List.idxOf_get hlt

end ECDLPv2.L153
