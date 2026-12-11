import ECDLPv2.L152_SecpFactorSlotDecoder

/-!
# L153: deterministic dense indexing of the valid L152 slots.

L152 gives a partial decoder on the rectangular slot space `Fin (2 * B)`.
This module filters that space in its natural order, retaining exactly the
slots whose coordinate decoder succeeds.  The resulting list is duplicate
free, and its `Fin length` indices are a constructive dense label space.

The rank operation is a recursive Nat search that returns a bounded index
directly.  It avoids `List.idxOf` and the generic membership-to-bound lemma.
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

/-- Find the first occurrence of a Nat and return its position with a bound
    tied to the input list length. -/
def findIndexFin : (xs : List Nat) → Nat → Option (Fin xs.length)
  | [], _ => none
  | x :: xs, value =>
      if x = value then
        some ⟨0, by simp⟩
      else
        match findIndexFin xs value with
        | none => none
        | some j => some j.succ

/-- A member of the list is found, together with a position whose value is it. -/
theorem findIndexFin_spec (xs : List Nat) (value : Nat)
    (hmem : value ∈ xs) :
    ∃ j : Fin xs.length,
      findIndexFin xs value = some j ∧ xs.get j = value := by
  induction xs generalizing value with
  | nil =>
      simp at hmem
  | cons x xs ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · subst value
        refine ⟨0, ?_, ?_⟩
        · simp [findIndexFin]
        · simp
      · by_cases hx : x = value
        · refine ⟨0, ?_, ?_⟩
          · simp [findIndexFin, hx]
          · exact hx
        · obtain ⟨j, hj, hget⟩ := ih value htail
          refine ⟨j.succ, ?_, ?_⟩
          · simp [findIndexFin, hx, hj]
          · simpa using hget

/-- The Nat search succeeds whenever the searched value is a list member. -/
theorem findIndexFin_isSome_of_mem (xs : List Nat) (value : Nat)
    (hmem : value ∈ xs) :
    (findIndexFin xs value).isSome = true := by
  obtain ⟨j, hfind, _hget⟩ := findIndexFin_spec xs value hmem
  simp [hfind]

/-- On a duplicate-free list, searching for the element at position `j`
    returns exactly `j`. -/
theorem findIndexFin_get (xs : List Nat) (j : Fin xs.length)
    (hnodup : xs.Nodup) :
    findIndexFin xs (xs.get j) = some j := by
  induction xs with
  | nil =>
      exact Fin.elim0 j
  | cons x xs ih =>
      cases j using Fin.cases with
      | zero =>
          simp [findIndexFin]
      | succ j =>
          have htailNodup : xs.Nodup := (List.nodup_cons.mp hnodup).2
          have hheadNe : x ≠ xs.get j := by
            intro hEq
            have hmem : x ∈ xs := hEq.symm ▸ (List.get_mem xs j)
            exact (List.nodup_cons.mp hnodup).1 hmem
          rw [List.get_cons_succ']
          simp only [findIndexFin, if_neg hheadNe]
          rw [ih j htailNodup]
          rfl

/-- Executably extract a value from an option after a successful `isSome`
    test.  The impossible `none` branch is eliminated by its Boolean proof. -/
def getSome {α : Type} : (o : Option α) → o.isSome = true → α
  | some x, _ => x
  | none, h => False.elim (by cases h)

/-- The executable extraction agrees with an explicit `some` certificate. -/
theorem getSome_eq_of_eq_some {α : Type} {o : Option α} {x : α}
    (h : o = some x) (hsome : o.isSome = true) :
    getSome o hsome = x := by
  cases h
  rfl

/-- Evaluating a successful recursive search returns the index from its
    `some` certificate, without using the dependent `Option.get`. -/
theorem findIndexFin_get_of_eq_some {xs : List Nat} {value : Nat}
    {j : Fin xs.length}
    (hfind : findIndexFin xs value = some j)
    (hsome : (findIndexFin xs value).isSome = true) :
    getSome (findIndexFin xs value) hsome = j := by
  exact getSome_eq_of_eq_some hfind hsome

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

/-- Convert a successful rectangular slot into its dense `Fin length` label. -/
def denseIndex (p a b B : Nat) (i : Fin (2 * B))
    (hvalid : (ECDLPv2.L152.decodeSlot p a b B i).isSome = true) :
    Fin (validSlotValues p a b B).length :=
  getSome (findIndexFin (validSlotValues p a b B) i.val)
    (findIndexFin_isSome_of_mem (validSlotValues p a b B) i.val
      ((mem_validSlotValues p a b B i).2 hvalid))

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
  unfold denseIndex
  exact findIndexFin_get_of_eq_some
    (by
      simpa only [denseSlot_value] using
        (findIndexFin_get (validSlotValues p a b B) j
          (validSlotValues_nodup p a b B)))
    (findIndexFin_isSome_of_mem (validSlotValues p a b B)
      (denseSlot p a b B j).val
      ((mem_validSlotValues p a b B (denseSlot p a b B j)).2
        (denseSlot_valid p a b B j)))

/-- A valid rectangular slot is recovered from its dense rank. -/
theorem denseSlot_denseIndex (p a b B : Nat) (i : Fin (2 * B))
    (hvalid : (ECDLPv2.L152.decodeSlot p a b B i).isSome = true) :
    denseSlot p a b B (denseIndex p a b B i hvalid) = i := by
  have hmem : i.val ∈ validSlotValues p a b B :=
    (mem_validSlotValues p a b B i).2 hvalid
  obtain ⟨j, hfind, hget⟩ :=
    findIndexFin_spec (validSlotValues p a b B) i.val hmem
  have hindex : denseIndex p a b B i hvalid = j := by
    unfold denseIndex
    exact findIndexFin_get_of_eq_some hfind
      (findIndexFin_isSome_of_mem (validSlotValues p a b B) i.val hmem)
  rw [hindex]
  apply Fin.ext
  change (validSlotValues p a b B).get j = i.val
  exact hget

end ECDLPv2.L153
