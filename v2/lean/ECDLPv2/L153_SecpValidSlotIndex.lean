import ECDLPv2.L152_SecpFactorSlotDecoder

/-!
# L153: deterministic dense indexing of the valid L152 slots.

The search returns an explicit certified Fin index together with the fact
that the list element at that index is the requested value.  This avoids a
separate Nat rank followed by proposition-to-data extraction.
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

/-- Find the first occurrence and return its bounded position together with
    a certificate that looking up that position yields the searched value.
    Both the index bound and lookup correctness are carried as erased proof
    fields; the recursive computation itself is a direct list traversal. -/
def findIndexCert : (xs : List Nat) → (value : Nat) →
    Option {j : Fin xs.length // xs.get j = value}
  | [], _ => none
  | x :: xs, value =>
      if hx : x = value then
        some ⟨0, by simp [hx]⟩
      else
        match findIndexCert xs value with
        | none => none
        | some cert =>
            some ⟨cert.1.succ, by
              simpa only [List.get_cons_succ'] using cert.2⟩

/-- Every member produces a successful certified search. -/
theorem findIndexCert_isSome_of_mem (xs : List Nat) (value : Nat)
    (hmem : value ∈ xs) :
    (findIndexCert xs value).isSome = true := by
  induction xs with
  | nil =>
      simp at hmem
  | cons x xs ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · subst value
        simp [findIndexCert]
      · by_cases hx : x = value
        · simp [findIndexCert, hx]
        · cases hrec : findIndexCert xs value with
          | none =>
              have hbad : False := by
                simpa [hrec] using ih htail
              exact hbad.elim
          | some cert =>
              simp [findIndexCert, hx, hrec]

/-- On a duplicate-free list, searching for the element at position `j`
    returns exactly the certificate for `j`. -/
theorem findIndexCert_get (xs : List Nat) (j : Fin xs.length)
    (hnodup : xs.Nodup) :
    findIndexCert xs (xs.get j) = some ⟨j, rfl⟩ := by
  induction xs with
  | nil =>
      exact Fin.elim0 j
  | cons x xs ih =>
      cases j using Fin.cases with
      | zero =>
          simp [findIndexCert]
      | succ j =>
          have htailNodup : xs.Nodup := (List.nodup_cons.mp hnodup).2
          have hheadNe : x ≠ xs.get j := by
            intro hEq
            have hmem : x ∈ xs := hEq.symm ▸ (List.get_mem xs j)
            exact (List.nodup_cons.mp hnodup).1 hmem
          change findIndexCert (x :: xs) (xs.get j) =
            some ⟨j.succ, rfl⟩
          simp only [findIndexCert, dite_eq_right hheadNe]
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

/-- Recover a rectangular slot from the natural value at dense position `j`.
    Membership in the mapped list supplies its bound by `2 * B`. -/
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

/-- Convert a successful rectangular slot into its dense certified label. -/
def denseIndex (p a b B : Nat) (i : Fin (2 * B))
    (hvalid : (ECDLPv2.L152.decodeSlot p a b B i).isSome = true) :
    Fin (validSlotValues p a b B).length :=
  (getSome
    (findIndexCert (validSlotValues p a b B) i.val)
    (findIndexCert_isSome_of_mem (validSlotValues p a b B) i.val
      ((mem_validSlotValues p a b B i).2 hvalid))).1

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
  have hfind :
      findIndexCert (validSlotValues p a b B) (denseSlot p a b B j).val =
        some ⟨j, rfl⟩ := by
    change findIndexCert (validSlotValues p a b B)
      ((validSlotValues p a b B).get j) = some ⟨j, rfl⟩
    exact findIndexCert_get (validSlotValues p a b B) j
      (validSlotValues_nodup p a b B)
  have hmem : (denseSlot p a b B j).val ∈ validSlotValues p a b B := by
    change (validSlotValues p a b B).get j ∈ validSlotValues p a b B
    exact List.get_mem _ _
  have hsome := findIndexCert_isSome_of_mem
    (validSlotValues p a b B) (denseSlot p a b B j).val hmem
  change (getSome
      (findIndexCert (validSlotValues p a b B) (denseSlot p a b B j).val)
      hsome).1.val = j.val
  have hcert := getSome_eq_of_eq_some hfind hsome
  exact congrArg (fun cert : {k : Fin (validSlotValues p a b B).length //
      (validSlotValues p a b B).get k = (denseSlot p a b B j).val} => cert.1.val) hcert

/-- A valid rectangular slot is recovered from its dense certified index. -/
theorem denseSlot_denseIndex (p a b B : Nat) (i : Fin (2 * B))
    (hvalid : (ECDLPv2.L152.decodeSlot p a b B i).isSome = true) :
    denseSlot p a b B (denseIndex p a b B i hvalid) = i := by
  have hmem : i.val ∈ validSlotValues p a b B :=
    (mem_validSlotValues p a b B i).2 hvalid
  have hsome := findIndexCert_isSome_of_mem
    (validSlotValues p a b B) i.val hmem
  apply Fin.ext
  change (validSlotValues p a b B).get
      (denseIndex p a b B i hvalid) = i.val
  unfold denseIndex
  exact (getSome
    (findIndexCert (validSlotValues p a b B) i.val) hsome).2

end ECDLPv2.L153
