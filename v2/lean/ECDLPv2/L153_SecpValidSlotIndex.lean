import ECDLPv2.L152_SecpFactorSlotDecoder

/-!
# L153: deterministic dense indexing of the valid L152 slots.

L152 gives a partial decoder on the rectangular slot space `Fin (2 * B)`.
This module filters that space in its natural order, retaining exactly the
slots whose coordinate decoder succeeds.  The resulting list is duplicate
free, and its `Fin length` indices are a constructive dense label space.

The rank search itself returns a plain Nat, independently of the input-list
length.  A separate theorem proves the bound needed to package that Nat as a
Fin.  This separation avoids dependent recursion through `Fin xs.length`.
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

/-- Find the first occurrence of a Nat.  The result is an unbounded Nat;
    `findIndexNat_spec` separately certifies that a successful result is in
    range.  Keeping the recursive codomain independent of `xs.length` is
    important: this definition is structurally recursive without dependent
    `Fin` recursion. -/
def findIndexNat : (xs : List Nat) → Nat → Option Nat
  | [], _ => none
  | x :: xs, value =>
      if x = value then
        some 0
      else
        match findIndexNat xs value with
        | none => none
        | some j => some (j + 1)

/-- A member is found at a bounded position whose list value is the member. -/
theorem findIndexNat_spec (xs : List Nat) (value : Nat)
    (hmem : value ∈ xs) :
    ∃ n, ∃ hn : n < xs.length,
      findIndexNat xs value = some n ∧ xs.get ⟨n, hn⟩ = value := by
  induction xs generalizing value with
  | nil =>
      simp at hmem
  | cons x xs ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · subst value
        refine ⟨0, by simp, ?_, ?_⟩
        · simp [findIndexNat]
        · simp
      · by_cases hx : x = value
        · refine ⟨0, by simp, ?_, ?_⟩
          · simp [findIndexNat, hx]
          · exact hx
        · obtain ⟨j, hjlt, hjfind, hjget⟩ := ih value htail
          have hbound : j + 1 < (x :: xs).length := by
            simpa using Nat.succ_lt_succ hjlt
          have hfin : (⟨j + 1, hbound⟩ : Fin (x :: xs).length) =
              (⟨j, hjlt⟩ : Fin xs.length).succ := by
            apply Fin.ext
            rfl
          refine ⟨j + 1, hbound, ?_, ?_⟩
          · simp [findIndexNat, hx, hjfind]
          · rw [hfin, List.get_cons_succ']
            exact hjget

/-- A member always yields a successful optional rank. -/
theorem findIndexNat_isSome_of_mem (xs : List Nat) (value : Nat)
    (hmem : value ∈ xs) :
    (findIndexNat xs value).isSome = true := by
  obtain ⟨n, _hn, hfind, _hget⟩ := findIndexNat_spec xs value hmem
  simp [hfind]

/-- On a duplicate-free list, the rank of the element at position `j` is
    exactly its Nat position. -/
theorem findIndexNat_get (xs : List Nat) (j : Fin xs.length)
    (hnodup : xs.Nodup) :
    findIndexNat xs (xs.get j) = some j.val := by
  induction xs with
  | nil =>
      exact Fin.elim0 j
  | cons x xs ih =>
      cases j using Fin.cases with
      | zero =>
          simp [findIndexNat]
      | succ j =>
          have htailNodup : xs.Nodup := (List.nodup_cons.mp hnodup).2
          have hheadNe : x ≠ xs.get j := by
            intro hEq
            have hmem : x ∈ xs := hEq.symm ▸ (List.get_mem xs j)
            exact (List.nodup_cons.mp hnodup).1 hmem
          rw [List.get_cons_succ']
          simp only [findIndexNat, if_neg hheadNe]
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

/-- The executable Nat rank is below the list length whenever the searched
    value is a member. -/
theorem findIndexNat_rank_lt (xs : List Nat) (value : Nat)
    (hmem : value ∈ xs) :
    getSome (findIndexNat xs value)
      (findIndexNat_isSome_of_mem xs value hmem) < xs.length := by
  obtain ⟨n, hn, hfind, _hget⟩ := findIndexNat_spec xs value hmem
  have hsome := findIndexNat_isSome_of_mem xs value hmem
  calc
    getSome (findIndexNat xs value) hsome = n :=
      getSome_eq_of_eq_some hfind hsome
    _ < xs.length := hn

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
    The executable rank is Nat-valued; this constructor uses the independently
    proved bound from `findIndexNat_rank_lt`. -/
def denseIndex (p a b B : Nat) (i : Fin (2 * B))
    (hvalid : (ECDLPv2.L152.decodeSlot p a b B i).isSome = true) :
    Fin (validSlotValues p a b B).length :=
  ⟨getSome (findIndexNat (validSlotValues p a b B) i.val)
      (findIndexNat_isSome_of_mem (validSlotValues p a b B) i.val
        ((mem_validSlotValues p a b B i).2 hvalid)),
    findIndexNat_rank_lt (validSlotValues p a b B) i.val
      ((mem_validSlotValues p a b B i).2 hvalid)⟩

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
  unfold denseIndex
  exact getSome_eq_of_eq_some
    (by
      simpa only [denseSlot_value] using
        (findIndexNat_get (validSlotValues p a b B) j
          (validSlotValues_nodup p a b B)))
    (findIndexNat_isSome_of_mem (validSlotValues p a b B)
      (denseSlot p a b B j).val
      ((mem_validSlotValues p a b B (denseSlot p a b B j)).2
        (denseSlot_valid p a b B j)))

/-- A valid rectangular slot is recovered from its dense rank. -/
theorem denseSlot_denseIndex (p a b B : Nat) (i : Fin (2 * B))
    (hvalid : (ECDLPv2.L152.decodeSlot p a b B i).isSome = true) :
    denseSlot p a b B (denseIndex p a b B i hvalid) = i := by
  have hmem : i.val ∈ validSlotValues p a b B :=
    (mem_validSlotValues p a b B i).2 hvalid
  obtain ⟨n, hn, hfind, hget⟩ :=
    findIndexNat_spec (validSlotValues p a b B) i.val hmem
  have hindex : denseIndex p a b B i hvalid = (⟨n, hn⟩ : Fin (validSlotValues p a b B).length) := by
    apply Fin.ext
    unfold denseIndex
    exact getSome_eq_of_eq_some hfind
      (findIndexNat_isSome_of_mem (validSlotValues p a b B) i.val hmem)
  rw [hindex]
  apply Fin.ext
  exact hget

end ECDLPv2.L153
