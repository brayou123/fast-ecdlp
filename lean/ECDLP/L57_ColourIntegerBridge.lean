import ECDLP.L57_Concrete

/-!
# Position-coloured Semaev encoding by pinned offset registers

This is an incremental module; it does not modify the upstream files.

The key design choice is to NOT expand x_i = z_i + c_i inside the old
quadratic forms.  Instead, the offset c_i is a separate slot, pinned by bits,
and the relation actualX_i - z_i - offset_i = 0 is a three-term linear form.
The original curve/addition forms are only relabelled to read actualX_i.

Consequences proved here:
* every coloured form still has mass <= 6 and at most 6 terms;
* every identity uses at most 12 slots;
* there are at most 21 (n+1) identities;
* the offset bit constraints pin the offset register exactly;
* SizeOK is inherited from the existing efficient gadget parameters with w_c=5;
* the position-box identity is exact;
* the resulting generic edge-network constants are 213696 and 214200m+1644.

The zero-based position blocks are a disjoint partition of `[0,(n+1)B)`;
in particular, the valid coordinate `x=0` is retained.
The integer-level witness transfer is developed in both directions below.
This file does NOT yet identify the finite edge-network count with the final
`GenSet` cardinality; that counting composition remains a separate theorem.
-/

noncomputable section
namespace ECDLP.L57Colour

open Finset ECDLP.L30 ECDLP.L34 ECDLP.L44 ECDLP.L54 ECDLP.L56 ECDLP.L57

variable {n : ℕ}

/-- Original slots plus four registers per point: actual x, offset, and their range slacks. -/
inductive ColourSlot (n : ℕ)
  | base : Slot n → ColourSlot n
  | actualX : Fin (n + 1) → ColourSlot n
  | offsetX : Fin (n + 1) → ColourSlot n
  | actualSlack : Fin (n + 1) → ColourSlot n
  | offsetSlack : Fin (n + 1) → ColourSlot n
  deriving DecidableEq, Fintype

/-- Original identities plus the shift equation and two range equations per point. -/
inductive ColourCn (n : ℕ)
  | old : Cn n → ColourCn n
  | shift : Fin (n + 1) → ColourCn n
  | actualRange : Fin (n + 1) → ColourCn n
  | offsetRange : Fin (n + 1) → ColourCn n
  deriving DecidableEq, Fintype

/-- Number of factor-base positions. -/
def colourM : ℕ := n + 1

/-- The position-i offset c_i = i B.  These blocks partition `[0,mB)`
without dropping the valid coordinate x=0. -/
def colourOffset (B : ℕ) (i : Fin (n + 1)) : ℕ := i.val * B

/-- On non-range equations the old x-slot is replaced by the actual-x register.
On old range equations we retain the base x-slot, which is z_i in [0,B). -/
def colourLift (c : Cn n) : Slot n → ColourSlot n
  | s =>
      match c with
      | .rng _ => .base s
      | _ =>
          match s with
          | .v (.x i) => .actualX i
          | _ => .base s

/-- Three-term linear equation actualX - z - offset = 0. -/
def colourShiftTerms (i : Fin (n + 1)) :
    List (ℤ × ColourSlot n × ColourSlot n) :=
  [ (1, .actualX i, .base (.cst .one)),
    (-1, .base (.v (.x i)), .base (.cst .one)),
    (-1, .offsetX i, .base (.cst .one)) ]

/-- Range equation v + slack + 1 - p = 0. -/
def colourRangeTerms (v s : ColourSlot n) :
    List (ℤ × ColourSlot n × ColourSlot n) :=
  [ (1, v, .base (.cst .one)),
    (1, s, .base (.cst .one)),
    (1, .base (.cst .one), .base (.cst .one)),
    (-1, .base (.cst .cp), .base (.cst .one)) ]

/-- Coloured identity lists. The old equations are relabelled, not expanded. -/
def colourFormL (sg : Fin (n + 1) → Sg) : ColourCn n →
    List (ℤ × ColourSlot n × ColourSlot n)
  | .old c => (formL sg c).map fun t =>
      (t.1, colourLift c t.2.1, colourLift c t.2.2)
  | .shift i => colourShiftTerms i
  | .actualRange i => colourRangeTerms (.actualX i) (.actualSlack i)
  | .offsetRange i => colourRangeTerms (.offsetX i) (.offsetSlack i)

/-- Quadratic-form object consumed by the existing gadget framework. -/
def colourForm (sg : Fin (n + 1) → Sg) (c : ColourCn n) : Form (ColourSlot n) :=
  mkF (colourFormL sg c)

/-- The coloured identity family adds exactly three identities per point. -/
def colourCnEquiv : ColourCn n ≃
    (Cn n ⊕ (Fin (n + 1) ⊕ (Fin (n + 1) ⊕ Fin (n + 1)))) where
  toFun
    | .old c => Sum.inl c
    | .shift i => Sum.inr (Sum.inl i)
    | .actualRange i => Sum.inr (Sum.inr (Sum.inl i))
    | .offsetRange i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl c => .old c
    | Sum.inr (Sum.inl i) => .shift i
    | Sum.inr (Sum.inr (Sum.inl i)) => .actualRange i
    | Sum.inr (Sum.inr (Sum.inr i)) => .offsetRange i
  left_inv c := by cases c <;> rfl
  right_inv c := by cases c with
    | inl c => rfl
    | inr c => cases c with
      | inl i => rfl
      | inr c => cases c with
        | inl i => rfl
        | inr i => rfl

theorem colourCn_card : Fintype.card (ColourCn n) =
    Fintype.card (Cn n) + 3 * (n + 1) := by
  rw [Fintype.card_congr (colourCnEquiv (n := n))]
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

theorem colourCn_card_le : Fintype.card (ColourCn n) ≤ 21 * (n + 1) := by
  have h := ECDLP.L57.card_Cn_le (n := n)
  rw [colourCn_card]
  omega

theorem colourForm_terms_le (sg : Fin (n + 1) → Sg) (c : ColourCn n) :
    (colourForm sg c).n ≤ 6 := by
  cases c with
  | old c =>
      simpa [colourForm, colourFormL] using ECDLP.L57.formL_len sg c
  | shift i => simp [colourForm, colourFormL, colourShiftTerms]
  | actualRange i => simp [colourForm, colourFormL, colourRangeTerms]
  | offsetRange i => simp [colourForm, colourFormL, colourRangeTerms]

theorem colourForm_mass_le (sg : Fin (n + 1) → Sg) (c : ColourCn n) :
    (colourForm sg c).mass ≤ 6 := by
  cases c with
  | old c =>
      have hm : (formL sg c).map (fun t => t.1.natAbs) |>.sum ≤ 6 := by
        have h := ECDLP.L44.mass_le sg c
        unfold formF at h
        rw [mass_mkF] at h
        exact h
      unfold colourForm
      rw [mass_mkF]
      simpa [colourFormL, List.map_map, Function.comp_def] using hm
  | shift i =>
      simp [colourForm, colourFormL, colourShiftTerms, mass_mkF]
  | actualRange i =>
      simp [colourForm, colourFormL, colourRangeTerms, mass_mkF]
  | offsetRange i =>
      simp [colourForm, colourFormL, colourRangeTerms, mass_mkF]

/-- Restrict a form to precisely the slots it reads. -/
def colourUsedSet {α : Type} [Fintype α] [DecidableEq α] (F : Form α) : Finset α :=
  (Finset.univ.image F.l) ∪ (Finset.univ.image F.r)

def colourRestrict {α : Type} [Fintype α] [DecidableEq α] (F : Form α) :
    Form {s : α // s ∈ colourUsedSet F} where
  n := F.n
  l i := ⟨F.l i, Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  r i := ⟨F.r i, Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  ε := F.ε

@[simp] theorem colourRestrict_mass {α : Type} [Fintype α] [DecidableEq α] (F : Form α) :
    (colourRestrict F).mass = F.mass := rfl

theorem colourUsedSet_card {α : Type} [Fintype α] [DecidableEq α] (F : Form α) :
    (colourUsedSet F).card ≤ 2 * F.n := by
  unfold colourUsedSet
  calc
    (Finset.univ.image F.l ∪ Finset.univ.image F.r).card
        ≤ (Finset.univ.image F.l).card + (Finset.univ.image F.r).card := Finset.card_union_le
    _ ≤ F.n + F.n := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * F.n := by omega

abbrev ColourUsed (sg : Fin (n + 1) → Sg) (c : ColourCn n) :=
  {s : ColourSlot n // s ∈ colourUsedSet (colourForm sg c)}

theorem colourUsed_card_le (sg : Fin (n + 1) → Sg) (c : ColourCn n) :
    Fintype.card (ColourUsed sg c) ≤ 12 := by
  rw [Fintype.card_coe]
  calc
    (colourUsedSet (colourForm sg c)).card ≤ 2 * (colourForm sg c).n :=
      colourUsedSet_card _
    _ ≤ 12 := by have h := colourForm_terms_le sg c; omega

/-- The per-identity form after restricting to its used slots. -/
def colourFamily (sg : Fin (n + 1) → Sg) {K : ℕ}
    (e : ColourCn n ≃ Fin K) (c : Fin K) : Form (ColourUsed sg (e.symm c)) :=
  colourRestrict (colourForm sg (e.symm c))

/-- Source constraints on coloured slots. Base slots retain the original prefix constraints;
only offsetX receives an additional pinned binary value. -/
def colourCl (I : Inst) (bW : ℕ) (sg : Fin (n + 1) → Sg)
    (xc : Fin (n + 1) → List (ℕ × Bool)) :
    ColourSlot n → List (ℕ × Bool)
  | .base (.v (.x _)) => []
  | .base s => Cl I bW sg (fun _ => []) s
  | .actualX i => xc i
  | .offsetX i => pinList bW (colourOffset I.X i)
  | .actualSlack _ => []
  | .offsetSlack _ => []


@[simp] theorem colourCl_base_eq (I : Inst) (bW : ℕ) (sg : Fin (n + 1) → Sg)
    (xc : Fin (n + 1) → List (ℕ × Bool)) (s : Slot n) :
    colourCl I bW sg xc (.base s) = Cl I bW sg (fun _ => []) s := by
  cases s with
  | v a =>
      cases a with
      | x i => simp [colourCl, Cl]
      | y i => simp [colourCl, Cl]
      | sx i => simp [colourCl, Cl]
      | sy i => simp [colourCl, Cl]
      | w i => simp [colourCl, Cl]
      | l i => simp [colourCl, Cl]
      | qc i => simp [colourCl, Cl]
      | q0 i => simp [colourCl, Cl]
      | q1 i => simp [colourCl, Cl]
      | q2 i => simp [colourCl, Cl]
      | q3 i => simp [colourCl, Cl]
  | sl a => simp [colourCl, Cl]
  | u i => simp [colourCl, Cl]
  | tg i => simp [colourCl, Cl]
  | cst c => simp [colourCl, Cl]

theorem colourCl_iff (I : Inst) (bW : ℕ) (sg : Fin (n + 1) → Sg)
    (xc : Fin (n + 1) → List (ℕ × Bool)) (V : ColourSlot n → ℕ)
    (hlt : ∀ s, V s < 2 ^ bW)
    (hcv : ∀ c, (I.cv c).toNat < 2 ^ bW)
    (hoff : ∀ i, colourOffset I.X i < 2 ^ bW) :
    (∀ s, ∀ jb ∈ colourCl I bW sg xc s, (V s).testBit jb.1 = jb.2) ↔
      (∀ c, V (.base (.cst c)) = (I.cv c).toNat) ∧
      (∀ i, sg i = .none → V (.base (.tg i)) = 0) ∧
      (∀ i, ∀ jb ∈ xc i, (V (.actualX i)).testBit jb.1 = jb.2) ∧
      (∀ i, V (.offsetX i) = colourOffset I.X i) := by
  constructor
  · intro h
    have hbase : ∀ s, ∀ jb ∈ Cl I bW sg (fun _ => []) s,
        (V (.base s)).testBit jb.1 = jb.2 := by
      intro s jb hjb
      apply h (.base s) jb
      rw [colourCl_base_eq]
      exact hjb
    have hb := (ECDLP.L44.Cl_iff I bW sg (fun _ => []) (fun s => V (.base s))
      (fun s => hlt (.base s)) hcv).1 hbase
    refine ⟨hb.1, hb.2.1, ?_, ?_⟩
    · intro i jb hjb
      exact h (.actualX i) jb hjb
    · intro i
      exact (ECDLP.L44.pin_iff (hlt (.offsetX i)) (hoff i))
        (fun jb hjb => h (.offsetX i) jb hjb)
  · rintro ⟨hc, htg, hxbits, hoffv⟩ s
    have hbase : ∀ t, ∀ jb ∈ Cl I bW sg (fun _ => []) t,
        (V (.base t)).testBit jb.1 = jb.2 :=
      (ECDLP.L44.Cl_iff I bW sg (fun _ => []) (fun t => V (.base t))
        (fun t => hlt (.base t)) hcv).2 ⟨hc, htg, by simp⟩
    cases s with
    | base t =>
        rw [colourCl_base_eq] at *
        exact hbase t
    | actualX i => exact hxbits i
    | offsetX i =>
        exact (ECDLP.L44.pin_iff (hlt (.offsetX i)) (hoff i)).2 (hoffv i)
    | actualSlack i => simp [colourCl]
    | offsetSlack i => simp [colourCl]

/-- The source-bit constraints do pin every special constant, including `one`.
This makes explicit the hypothesis required by the form-evaluation lemmas below. -/
theorem colourPinnedValues (I : Inst) (bW : ℕ) (sg : Fin (n + 1) → Sg)
    (xc : Fin (n + 1) → List (ℕ × Bool)) (V : ColourSlot n → ℕ)
    (hlt : ∀ s, V s < 2 ^ bW)
    (hcv : ∀ c, (I.cv c).toNat < 2 ^ bW)
    (hoff : ∀ i, colourOffset I.X i < 2 ^ bW)
    (hBits : ∀ s, ∀ jb ∈ colourCl I bW sg xc s, (V s).testBit jb.1 = jb.2) :
    V (.base (.cst .one)) = 1 ∧
    V (.base (.cst .cX)) = I.X ∧
    V (.base (.cst .cp)) = I.p ∧
    ∀ i, V (.offsetX i) = colourOffset I.X i := by
  have h := (colourCl_iff I bW sg xc V hlt hcv hoff).1 hBits
  rcases h with ⟨hc, _htg, _hxbits, hoffv⟩
  refine ⟨?_, ?_, ?_, hoffv⟩
  · simpa using hc .one
  · simpa using hc .cX
  · simpa using hc .cp

/-- Exact shift evaluation before using the pinned `one` register. -/
theorem colourShift_eval_raw (sg : Fin (n + 1) → Sg) (i : Fin (n + 1))
    (W : ColourSlot n → ℤ) :
    HVz (colourForm sg (.shift i)) W =
      W (.base (.cst .one)) *
        (W (.actualX i) - W (.base (.v (.x i))) - W (.offsetX i)) := by
  simp [colourForm, colourFormL, colourShiftTerms, HVz_mkF]
  ring

/-- The useful linear equation follows only after the pinned constant is known to be one. -/
theorem colourShift_eval (sg : Fin (n + 1) → Sg) (i : Fin (n + 1))
    (W : ColourSlot n → ℤ)
    (hOne : W (.base (.cst .one)) = 1) :
    HVz (colourForm sg (.shift i)) W =
      W (.actualX i) - W (.base (.v (.x i))) - W (.offsetX i) := by
  rw [colourShift_eval_raw, hOne]
  ring

/-- Exact actual-coordinate range equation before using the pinned `one` register. -/
theorem colourActualRange_eval_raw (sg : Fin (n + 1) → Sg) (i : Fin (n + 1))
    (W : ColourSlot n → ℤ) :
    HVz (colourForm sg (.actualRange i)) W =
      W (.base (.cst .one)) *
        (W (.actualX i) + W (.actualSlack i) + W (.base (.cst .one)) -
          W (.base (.cst .cp))) := by
  simp [colourForm, colourFormL, colourRangeTerms, HVz_mkF]
  ring

theorem colourActualRange_eval (sg : Fin (n + 1) → Sg) (i : Fin (n + 1))
    (W : ColourSlot n → ℤ)
    (hOne : W (.base (.cst .one)) = 1) :
    HVz (colourForm sg (.actualRange i)) W =
      W (.actualX i) + W (.actualSlack i) + 1 - W (.base (.cst .cp)) := by
  rw [colourActualRange_eval_raw, hOne]
  ring

/-- Exact offset-coordinate range equation before using the pinned `one` register. -/
theorem colourOffsetRange_eval_raw (sg : Fin (n + 1) → Sg) (i : Fin (n + 1))
    (W : ColourSlot n → ℤ) :
    HVz (colourForm sg (.offsetRange i)) W =
      W (.base (.cst .one)) *
        (W (.offsetX i) + W (.offsetSlack i) + W (.base (.cst .one)) -
          W (.base (.cst .cp))) := by
  simp [colourForm, colourFormL, colourRangeTerms, HVz_mkF]
  ring

theorem colourOffsetRange_eval (sg : Fin (n + 1) → Sg) (i : Fin (n + 1))
    (W : ColourSlot n → ℤ)
    (hOne : W (.base (.cst .one)) = 1) :
    HVz (colourForm sg (.offsetRange i)) W =
      W (.offsetX i) + W (.offsetSlack i) + 1 - W (.base (.cst .cp)) := by
  rw [colourOffsetRange_eval_raw, hOne]
  ring

/-- The old equations are evaluated on precisely the relabelled old slots.
For an old range equation this deliberately reads the base x-register; for
curve/addition equations it reads `actualX`, exactly as `colourLift` specifies. -/
def colourOldView (c : Cn n) (W : ColourSlot n → ℤ) : Slot n → ℤ :=
  fun s => W (colourLift c s)

theorem colourOldForm_eval (sg : Fin (n + 1) → Sg) (c : Cn n)
    (W : ColourSlot n → ℤ) :
    HVz (colourForm sg (.old c)) W =
      HVz (formF sg c) (colourOldView c W) := by
  rw [colourForm, colourFormL, HVz_mkF, formF, HVz_mkF]
  simp [colourOldView]

/-- The old x-range identity remains on the base coordinate z_i in [0,B). -/
theorem colourBaseXRange_eval (sg : Fin (n + 1) → Sg) (i : Fin (n + 1))
    (W : ColourSlot n → ℤ) (hOne : W (.base (.cst .one)) = 1) :
    HVz (colourForm sg (.old (.rng (.x i)))) W =
      W (.base (.v (.x i))) + W (.base (.sl (.x i))) + 1 -
        W (.base (.cst .cX)) := by
  rw [colourOldForm_eval]
  simp [colourOldView, formF, formL, bnd, HVz_mkF, hOne]

/-- Exact integer interval represented by a position-coloured coordinate. -/
def positionBox (B : ℕ) (i : Fin (n + 1)) (x : ℤ) : Prop :=
  (colourOffset B i : ℤ) ≤ x ∧ x < (((i.val + 1) * B : ℕ) : ℤ)

theorem colour_box_iff (B : ℕ) (i : Fin (n + 1)) (z : ℤ) :
    (0 ≤ z ∧ z < (B : ℤ)) ↔
      positionBox B i (z + (colourOffset B i : ℤ)) := by
  unfold positionBox colourOffset
  have hmul : (i.val + 1) * B = i.val * B + B := by ring
  have hmulZ : (((i.val + 1) * B : ℕ) : ℤ) =
      ((i.val * B : ℕ) : ℤ) + B := by exact_mod_cast hmul
  constructor
  · rintro ⟨hz, hB⟩
    constructor
    · linarith
    · rw [hmulZ]
      linarith
  · intro h
    constructor
    · linarith
    · rw [hmulZ] at h
      linarith

theorem colour_offset_lt (B p : ℕ) (hp : (n + 1) * B < p)
    (i : Fin (n + 1)) : colourOffset B i < p := by
  have hi : i.val ≤ n + 1 := by omega
  have hmul := Nat.mul_le_mul_right B hi
  unfold colourOffset
  omega

/-- The colour shift, old base range, and actual range together force the
actual x-coordinate into its prescribed disjoint interval. -/
theorem colour_position_box_from_forms (B p : ℕ)
    (hB : 0 < B) (i : Fin (n + 1)) (sg : Fin (n + 1) → Sg)
    (W : ColourSlot n → ℤ)
    (hOne : W (.base (.cst .one)) = 1)
    (hBound : W (.base (.cst .cX)) = (B : ℤ))
    (hPrime : W (.base (.cst .cp)) = (p : ℤ))
    (hOffset : W (.offsetX i) = ((colourOffset B i : ℕ) : ℤ))
    (hBaseX : 0 ≤ W (.base (.v (.x i))))
    (hBaseSlack : 0 ≤ W (.base (.sl (.x i))))
    (hActualSlack : 0 ≤ W (.actualSlack i))
    (hShift : HVz (colourForm sg (.shift i)) W = 0)
    (hBaseRange : HVz (colourForm sg (.old (.rng (.x i)))) W = 0)
    (hActualRange : HVz (colourForm sg (.actualRange i)) W = 0) :
    positionBox B i (W (.actualX i)) ∧
      0 ≤ W (.actualX i) ∧ W (.actualX i) < p := by
  have hShift' := colourShift_eval sg i W hOne
  have hBase' := colourBaseXRange_eval sg i W hOne
  have hActual' := colourActualRange_eval sg i W hOne
  rw [hShift] at hShift'
  rw [hBaseRange] at hBase'
  rw [hActualRange] at hActual'
  have hzUpper : W (.base (.v (.x i))) < B := by
    rw [hBound] at hBase'
    nlinarith
  have hActualEq : W (.actualX i) =
      W (.base (.v (.x i))) + (colourOffset B i : ℤ) := by
    rw [hOffset] at hShift'
    exact by linarith
  have hBox : positionBox B i (W (.actualX i)) := by
    rw [hActualEq]
    exact (colour_box_iff B i (W (.base (.v (.x i))))).1
      ⟨hBaseX, hzUpper⟩
  have hActualUpper : W (.actualX i) < p := by
    rw [hPrime] at hActual'
    nlinarith
  have hOffsetNonneg : 0 ≤ (colourOffset B i : ℤ) := by
    unfold colourOffset
    positivity
  have hActualNonneg : 0 ≤ W (.actualX i) := by
    rw [hActualEq]
    linarith
  exact ⟨hBox, hActualNonneg, hActualUpper⟩

/-- The x-bound needed by the recovered ordinary L44 assignment. -/
def colourTargetBound (B : ℕ) : ℕ := (n + 1) * B

/-- The ordinary L44 instance uses the full union of all positional boxes. -/
def colourTargetInst (I : Inst) (B : ℕ) : Inst :=
  { I with X := colourTargetBound B }

/-- Reconstruct the ordinary L44 slot valuation from a coloured valuation.
The actual coordinate is used for every ordinary equation; its ordinary range slack
is reconstructed from the enlarged bound instead of reusing the base-box slack. -/
def colourTargetView (B : ℕ) (W : ColourSlot n → ℤ) : Slot n → ℤ
  | .v (.x i) => W (.actualX i)
  | .sl (.x i) => (colourTargetBound B : ℤ) - 1 - W (.actualX i)
  | .cst .cX => colourTargetBound B
  | s => W (.base s)

@[simp] theorem colourTargetView_x (B : ℕ) (W : ColourSlot n → ℤ)
    (i : Fin (n + 1)) :
    colourTargetView B W (.v (.x i)) = W (.actualX i) := rfl

@[simp] theorem colourTargetView_x_sl (B : ℕ) (W : ColourSlot n → ℤ)
    (i : Fin (n + 1)) :
    colourTargetView B W (.sl (.x i)) =
      (colourTargetBound B : ℤ) - 1 - W (.actualX i) := rfl

@[simp] theorem colourTargetView_cX (B : ℕ) (W : ColourSlot n → ℤ) :
    colourTargetView B W (.cst .cX) = (colourTargetBound B : ℤ) := rfl

theorem colourTargetView_constants (I : Inst) (B : ℕ) (W : ColourSlot n → ℤ)
    (hBaseConst : ∀ c, W (.base (.cst c)) = I.cv c) :
    ∀ c, colourTargetView B W (.cst c) = (colourTargetInst I B).cv c := by
  intro c
  cases c <;> simp [colourTargetView, colourTargetInst, colourTargetBound,
    Inst.cv, hBaseConst]

theorem colourTargetView_nonneg (B : ℕ) (W : ColourSlot n → ℤ)
    (hBase : ∀ s, 0 ≤ W (.base s))
    (hBox : ∀ i, positionBox B i (W (.actualX i))) :
    ∀ s, 0 ≤ colourTargetView B W s := by
  intro s
  cases s with
  | v a =>
    cases a with
    | x i =>
      have h := (hBox i).1
      simp only [colourTargetView]
      exact le_trans (by positivity : 0 ≤ (colourOffset B i : ℤ)) h
    | _ => exact hBase (.v a)
  | sl a =>
    cases a with
    | x i =>
      have hi : i.val + 1 ≤ n + 1 := Nat.succ_le_of_lt i.isLt
      have hm : (i.val + 1) * B ≤ (n + 1) * B := Nat.mul_le_mul_right B hi
      have hu : W (.actualX i) < (((n + 1) * B : ℕ) : ℤ) :=
        (hBox i).2.trans_le (by exact_mod_cast hm)
      simp only [colourTargetView, colourTargetBound]
      omega
    | _ => exact hBase (.sl a)
  | u i => exact hBase (.u i)
  | tg i => exact hBase (.tg i)
  | cst c =>
    cases c with
    | cX => simp [colourTargetView, colourTargetBound]; positivity
    | _ => exact hBase (.cst c)

/-- For every old identity except the old x-range identity, the relabelled
coloured form is exactly the ordinary form evaluated on `colourTargetView`.
The x-range identity is intentionally handled by the reconstructed slack. -/
theorem colourOldForm_target_eval (sg : Fin (n + 1) → Sg) (B : ℕ)
    (c : Cn n) (W : ColourSlot n → ℤ)
    (hNoXRange : ∀ i, c ≠ .rng (.x i)) :
    HVz (colourForm sg (.old c)) W =
      HVz (formF sg c) (colourTargetView B W) := by
  rw [colourOldForm_eval]
  cases c with
  | rng a =>
    cases a with
    | x i => exact False.elim (hNoXRange i rfl)
    | y i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
        formF, formL, tailT, bnd, HVz_mkF]
    | sx i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
        formF, formL, tailT, bnd, HVz_mkF]
    | sy i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
        formF, formL, tailT, bnd, HVz_mkF]
    | w i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
        formF, formL, tailT, bnd, HVz_mkF]
    | l i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
        formF, formL, tailT, bnd, HVz_mkF]
    | qc i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
        formF, formL, tailT, bnd, HVz_mkF]
    | q0 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
        formF, formL, tailT, bnd, HVz_mkF]
    | q1 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
        formF, formL, tailT, bnd, HVz_mkF]
    | q2 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
        formF, formL, tailT, bnd, HVz_mkF]
    | q3 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
        formF, formL, tailT, bnd, HVz_mkF]
  | _ =>
    simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring

/-- The ordinary x-range identity is automatic on the reconstructed view:
its slack is `X_big - 1 - actualX`. -/
theorem colourTargetXRange_zero (sg : Fin (n + 1) → Sg) (B : ℕ)
    (i : Fin (n + 1)) (W : ColourSlot n → ℤ)
    (hOne : W (.base (.cst .one)) = 1) :
    HVz (formF sg (.rng (.x i))) (colourTargetView B W) = 0 := by
  simp [formF, formL, HVz_mkF, colourTargetView, colourTargetBound, bnd, hOne]
  ring

/-- All ordinary L44 identities vanish on the reconstructed valuation.
The only exceptional old identity is the x-range identity, which is zero by
construction and does not reuse the base-box range equation. -/
theorem colourTargetForms_zero (sg : Fin (n + 1) → Sg) (B : ℕ)
    (W : ColourSlot n → ℤ) (hOne : W (.base (.cst .one)) = 1)
    (hColourForms : ∀ c, HVz (colourForm sg c) W = 0) :
    ∀ c, HVz (formF sg c) (colourTargetView B W) = 0 := by
  intro c
  by_cases hx : ∃ i, c = .rng (.x i)
  · rcases hx with ⟨i, rfl⟩
    exact colourTargetXRange_zero sg B i W hOne
  · have hEq := colourOldForm_target_eval sg B c W (by
      intro i hi
      exact hx ⟨i, hi⟩)
    rw [← hEq]
    exact hColourForms (.old c)

/--
Forward half of the integer witness bridge.
A natural coloured valuation satisfying all coloured forms and all source bit
constraints yields an ordinary `IntAssign` at the enlarged x-bound
`X_big=(n+1)I.X`, with the same sign/prefix constraints and with each x-coordinate
in its prescribed positional box.
-/
theorem colourInteger_to_intAssign (I : Inst) (bW : ℕ)
    (sg : Fin (n + 1) → Sg) (xc : Fin (n + 1) → List (ℕ × Bool))
    (V : ColourSlot n → ℕ)
    (hB : 0 < I.X)
    (hXleP : colourTargetBound I.X ≤ I.p)
    (hlt : ∀ s, V s < 2 ^ bW)
    (hcv0 : ∀ c, 0 ≤ I.cv c)
    (hcv : ∀ c, (I.cv c).toNat < 2 ^ bW)
    (hoff : ∀ i, colourOffset I.X i < 2 ^ bW)
    (hBits : ∀ s, ∀ jb ∈ colourCl I bW sg xc s, (V s).testBit jb.1 = jb.2)
    (hForms : ∀ c, HVz (colourForm sg c) (fun s => (V s : ℤ)) = 0) :
    ∃ t : ECDLP.L30.IntAssign n,
      ECDLP.L44.IOK (colourTargetInst I I.X) t ∧
      ECDLP.L44.SignOK (colourTargetInst I I.X) sg t ∧
      ECDLP.L44.XB xc t ∧
      (∀ i, positionBox I.X i ((t.P i).1)) ∧
      colourTargetView I.X (fun s => (V s : ℤ)) =
        ECDLP.L44.Vt (colourTargetInst I I.X) sg t := by
  let W : ColourSlot n → ℤ := fun s => (V s : ℤ)
  have hCl := (colourCl_iff I bW sg xc V hlt hcv hoff).1 hBits
  rcases hCl with ⟨hConstNat, hTgNat, hXBits, hOffsetNat⟩
  have hOne : W (.base (.cst .one)) = 1 := by
    simp [W, hConstNat .one, Inst.cv]
  have hBound : W (.base (.cst .cX)) = (I.X : ℤ) := by
    simp [W, hConstNat .cX, Inst.cv]
  have hPrime : W (.base (.cst .cp)) = (I.p : ℤ) := by
    simp [W, hConstNat .cp, Inst.cv]
  have hOffset : ∀ i, W (.offsetX i) = (colourOffset I.X i : ℤ) := by
    intro i
    simp [W, hOffsetNat i]
  have hBaseX : ∀ i, 0 ≤ W (.base (.v (.x i))) := by
    intro i
    positivity
  have hBaseSlack : ∀ i, 0 ≤ W (.base (.sl (.x i))) := by
    intro i
    positivity
  have hActualSlack : ∀ i, 0 ≤ W (.actualSlack i) := by
    intro i
    positivity
  have hPos : ∀ i, positionBox I.X i (W (.actualX i)) := by
    intro i
    exact (colour_position_box_from_forms I.X I.p hB i sg W hOne hBound hPrime
      (hOffset i) (hBaseX i) (hBaseSlack i) (hActualSlack i)
      (hForms (.shift i)) (hForms (.old (.rng (.x i))))
      (hForms (.actualRange i))).1
  have hBaseNN : ∀ s, 0 ≤ W (.base s) := by
    intro s
    positivity
  let W' : Slot n → ℤ := colourTargetView I.X W
  have hWNN : ∀ s, 0 ≤ W' s := by
    intro s
    exact colourTargetView_nonneg I.X W hBaseNN hPos s
  have hBaseConst : ∀ c, W (.base (.cst c)) = I.cv c := by
    intro c
    simpa [W, hConstNat c] using Int.toNat_of_nonneg (hcv0 c)
  have hWConst : ∀ c, W' (.cst c) = (colourTargetInst I I.X).cv c :=
    colourTargetView_constants I I.X W hBaseConst
  have hTg : ∀ i, sg i = .none → W' (.tg i) = 0 := by
    intro i hi
    simp [W', colourTargetView, W, hTgNat i hi]
  have hTargetForms : ∀ c, HVz (formF sg c) W' = 0 :=
    colourTargetForms_zero sg I.X W hOne hForms
  obtain ⟨hIOK, hSign, hView⟩ :=
    ECDLP.L44.corr_bwd (colourTargetInst I I.X) sg W' hWNN hWConst hTg hTargetForms
  let t : ECDLP.L30.IntAssign n := ECDLP.L44.tOf W'
  have hXB : ECDLP.L44.XB xc t := by
    intro i jb hjb
    have hcoord : (t.P i).1.toNat = V (.actualX i) := by
      simp [t, ECDLP.L44.tOf, W', colourTargetView, W, Int.toNat_natCast]
    simpa [hcoord] using hXBits i jb hjb
  have hPosT : ∀ i, positionBox I.X i ((t.P i).1) := by
    intro i
    simpa [t, ECDLP.L44.tOf, W', colourTargetView, W] using hPos i
  exact ⟨t, hIOK, hSign, hXB, hPosT, hView⟩

/-- Canonical coloured valuation associated with an ordinary L44 assignment.
The ordinary x-coordinate is decomposed as `z_i + i*B`; all other old
registers are copied from the canonical L44 valuation. -/
def colourFromInt (I : Inst) (B : ℕ) (sg : Fin (n + 1) → Sg)
    (t : ECDLP.L30.IntAssign n) : ColourSlot n → ℤ
  | .base (.v (.x i)) => (t.P i).1 - (colourOffset B i : ℤ)
  | .base (.sl (.x i)) => (B : ℤ) - 1 - ((t.P i).1 - (colourOffset B i : ℤ))
  | .base (.cst .cX) => (B : ℤ)
  | .base s => ECDLP.L44.Vt (colourTargetInst I B) sg t s
  | .actualX i => (t.P i).1
  | .offsetX i => (colourOffset B i : ℤ)
  | .actualSlack i => (I.p : ℤ) - 1 - (t.P i).1
  | .offsetSlack i => (I.p : ℤ) - 1 - (colourOffset B i : ℤ)

/-- The reconstructed ordinary view of `colourFromInt` is exactly the
canonical L44 valuation. -/
theorem colourTargetView_fromInt (I : Inst) (B : ℕ)
    (sg : Fin (n + 1) → Sg) (t : ECDLP.L30.IntAssign n) :
    colourTargetView B (colourFromInt I B sg t) =
      ECDLP.L44.Vt (colourTargetInst I B) sg t := by
  funext s
  cases s with
  | v a =>
    cases a <;> simp [colourTargetView, colourFromInt, ECDLP.L44.Vt,
      ECDLP.L44.Var.get, colourTargetInst, colourTargetBound, Inst.cv]
  | sl a =>
    cases a <;> simp [colourTargetView, colourFromInt, ECDLP.L44.Vt,
      ECDLP.L44.Var.get, ECDLP.L44.bnd, colourTargetInst, colourTargetBound, Inst.cv]
  | u i => simp [colourTargetView, colourFromInt, ECDLP.L44.Vt,
      ECDLP.L44.Var.get, colourTargetInst, Inst.cv]
  | tg i => simp [colourTargetView, colourFromInt, ECDLP.L44.Vt,
      ECDLP.L44.Var.get, colourTargetInst, Inst.cv]
  | cst c =>
    cases c <;> simp [colourTargetView, colourFromInt, ECDLP.L44.Vt,
      ECDLP.L44.Var.get, colourTargetInst, colourTargetBound, Inst.cv]

/-- Reverse half at the integer-form level: every ordinary assignment in the
positional boxes produces a coloured valuation satisfying every coloured form. -/
theorem colourFromInt_forms_zero (I : Inst) (B : ℕ)
    (sg : Fin (n + 1) → Sg) (t : ECDLP.L30.IntAssign n)
    (hIOK : ECDLP.L44.IOK (colourTargetInst I B) t)
    (hSign : ECDLP.L44.SignOK (colourTargetInst I B) sg t)
    (hPos : ∀ i, positionBox B i ((t.P i).1)) :
    ∀ c, HVz (colourForm sg c) (colourFromInt I B sg t) = 0 := by
  let W : ColourSlot n → ℤ := colourFromInt I B sg t
  have hOne : W (.base (.cst .one)) = 1 := by
    simp [W, colourFromInt, ECDLP.L44.Vt, colourTargetInst, Inst.cv]
  have hView : colourTargetView B W =
      ECDLP.L44.Vt (colourTargetInst I B) sg t :=
    colourTargetView_fromInt I B sg t
  intro c
  cases c with
  | old c =>
    by_cases hx : ∃ i, c = .rng (.x i)
    · rcases hx with ⟨i, rfl⟩
      simp [W, colourForm, colourFormL, colourLift, colourRangeTerms,
        colourFromInt, ECDLP.L44.Vt, ECDLP.L44.Var.get,
        colourTargetInst, colourTargetBound, Inst.cv, ECDLP.L44.bnd,
        HVz_mkF]
      ring
    · have hEq := colourOldForm_target_eval sg B c W (by
        intro i hi
        exact hx ⟨i, hi⟩)
      rw [hEq, hView]
      exact ECDLP.L44.corr_fwd (colourTargetInst I B) sg t hIOK hSign c
  | shift i =>
    rw [colourShift_eval sg i W hOne]
    simp [W, colourFromInt]
    ring
  | actualRange i =>
    rw [colourActualRange_eval sg i W hOne]
    simp [W, colourFromInt, ECDLP.L44.Vt, colourTargetInst, Inst.cv]
    ring
  | offsetRange i =>
    rw [colourOffsetRange_eval sg i W hOne]
    simp [W, colourFromInt, ECDLP.L44.Vt, colourTargetInst, Inst.cv]
    ring

/-- The ordinary view drops the base-box pair and auxiliary range registers.
The shift, range identities, and pinned constants recover every dropped register,
so the ordinary view is injective on coloured solutions. -/
theorem colourValuation_ext_of_forms (B : ℕ)
    (sg : Fin (n + 1) → Sg) (W₁ W₂ : ColourSlot n → ℤ)
    (hOne₁ : W₁ (.base (.cst .one)) = 1)
    (hOne₂ : W₂ (.base (.cst .one)) = 1)
    (hBound₁ : W₁ (.base (.cst .cX)) = (B : ℤ))
    (hBound₂ : W₂ (.base (.cst .cX)) = (B : ℤ))
    (hOffset₁ : ∀ i, W₁ (.offsetX i) = (colourOffset B i : ℤ))
    (hOffset₂ : ∀ i, W₂ (.offsetX i) = (colourOffset B i : ℤ))
    (hForms₁ : ∀ c, HVz (colourForm sg c) W₁ = 0)
    (hForms₂ : ∀ c, HVz (colourForm sg c) W₂ = 0)
    (hView : colourTargetView B W₁ = colourTargetView B W₂) :
    W₁ = W₂ := by
  have hActual : ∀ i, W₁ (.actualX i) = W₂ (.actualX i) := by
    intro i
    have h := congrFun hView (.v (.x i))
    simpa [colourTargetView] using h
  have hOffset : ∀ i, W₁ (.offsetX i) = W₂ (.offsetX i) := by
    intro i
    rw [hOffset₁ i, hOffset₂ i]
  have hCP : W₁ (.base (.cst .cp)) = W₂ (.base (.cst .cp)) := by
    have h := congrFun hView (.cst .cp)
    simpa [colourTargetView] using h
  have hBaseX : ∀ i, W₁ (.base (.v (.x i))) = W₂ (.base (.v (.x i))) := by
    intro i
    have hs₁ := colourShift_eval sg i W₁ hOne₁
    have hs₂ := colourShift_eval sg i W₂ hOne₂
    rw [hForms₁ (.shift i)] at hs₁
    rw [hForms₂ (.shift i)] at hs₂
    linarith [hActual i, hOffset i]
  have hBaseSlack : ∀ i, W₁ (.base (.sl (.x i))) = W₂ (.base (.sl (.x i))) := by
    intro i
    have hr₁ := colourBaseXRange_eval sg i W₁ hOne₁
    have hr₂ := colourBaseXRange_eval sg i W₂ hOne₂
    rw [hForms₁ (.old (.rng (.x i))), hBound₁] at hr₁
    rw [hForms₂ (.old (.rng (.x i))), hBound₂] at hr₂
    linarith [hBaseX i]
  have hActualSlack : ∀ i,
      W₁ (.actualSlack i) = W₂ (.actualSlack i) := by
    intro i
    have hr₁ := colourActualRange_eval sg i W₁ hOne₁
    have hr₂ := colourActualRange_eval sg i W₂ hOne₂
    rw [hForms₁ (.actualRange i)] at hr₁
    rw [hForms₂ (.actualRange i)] at hr₂
    linarith [hActual i, hCP]
  have hOffsetSlack : ∀ i,
      W₁ (.offsetSlack i) = W₂ (.offsetSlack i) := by
    intro i
    have hr₁ := colourOffsetRange_eval sg i W₁ hOne₁
    have hr₂ := colourOffsetRange_eval sg i W₂ hOne₂
    rw [hForms₁ (.offsetRange i)] at hr₁
    rw [hForms₂ (.offsetRange i)] at hr₂
    linarith [hOffset i, hCP]
  funext s
  cases s with
  | base s =>
    cases s with
    | v a =>
      cases a with
      | x i => exact hBaseX i
      | y i => simpa [colourTargetView] using congrFun hView (.v (.y i))
      | sx i => simpa [colourTargetView] using congrFun hView (.v (.sx i))
      | sy i => simpa [colourTargetView] using congrFun hView (.v (.sy i))
      | w i => simpa [colourTargetView] using congrFun hView (.v (.w i))
      | l i => simpa [colourTargetView] using congrFun hView (.v (.l i))
      | qc i => simpa [colourTargetView] using congrFun hView (.v (.qc i))
      | q0 i => simpa [colourTargetView] using congrFun hView (.v (.q0 i))
      | q1 i => simpa [colourTargetView] using congrFun hView (.v (.q1 i))
      | q2 i => simpa [colourTargetView] using congrFun hView (.v (.q2 i))
      | q3 i => simpa [colourTargetView] using congrFun hView (.v (.q3 i))
    | sl a =>
      cases a with
      | x i => exact hBaseSlack i
      | y i => simpa [colourTargetView] using congrFun hView (.sl (.y i))
      | sx i => simpa [colourTargetView] using congrFun hView (.sl (.sx i))
      | sy i => simpa [colourTargetView] using congrFun hView (.sl (.sy i))
      | w i => simpa [colourTargetView] using congrFun hView (.sl (.w i))
      | l i => simpa [colourTargetView] using congrFun hView (.sl (.l i))
      | qc i => simpa [colourTargetView] using congrFun hView (.sl (.qc i))
      | q0 i => simpa [colourTargetView] using congrFun hView (.sl (.q0 i))
      | q1 i => simpa [colourTargetView] using congrFun hView (.sl (.q1 i))
      | q2 i => simpa [colourTargetView] using congrFun hView (.sl (.q2 i))
      | q3 i => simpa [colourTargetView] using congrFun hView (.sl (.q3 i))
    | u i => simpa [colourTargetView] using congrFun hView (.u i)
    | tg i => simpa [colourTargetView] using congrFun hView (.tg i)
    | cst c =>
      cases c with
      | one => simpa [colourTargetView] using congrFun hView (.cst .one)
      | cp => simpa [colourTargetView] using congrFun hView (.cst .cp)
      | ca => simpa [colourTargetView] using congrFun hView (.cst .ca)
      | cb => simpa [colourTargetView] using congrFun hView (.cst .cb)
      | cOp => simpa [colourTargetView] using congrFun hView (.cst .cOp)
      | cX => exact hBound₁.trans hBound₂.symm
      | cN => simpa [colourTargetView] using congrFun hView (.cst .cN)
      | cRx => simpa [colourTargetView] using congrFun hView (.cst .cRx)
      | cRy => simpa [colourTargetView] using congrFun hView (.cst .cRy)
      | cc0 => simpa [colourTargetView] using congrFun hView (.cst .cc0)
      | cc1 => simpa [colourTargetView] using congrFun hView (.cst .cc1)
  | actualX i => exact hActual i
  | offsetX i => exact hOffset i
  | actualSlack i => exact hActualSlack i
  | offsetSlack i => exact hOffsetSlack i

/-- Strong forward statement: after decoding a coloured witness to `IntAssign`,
re-encoding that assignment recovers every original coloured register. -/
theorem colourInteger_decode_exact (I : Inst) (bW : ℕ)
    (sg : Fin (n + 1) → Sg) (xc : Fin (n + 1) → List (ℕ × Bool))
    (V : ColourSlot n → ℕ)
    (hB : 0 < I.X)
    (hXleP : colourTargetBound I.X ≤ I.p)
    (hlt : ∀ s, V s < 2 ^ bW)
    (hcv0 : ∀ c, 0 ≤ I.cv c)
    (hcv : ∀ c, (I.cv c).toNat < 2 ^ bW)
    (hoff : ∀ i, colourOffset I.X i < 2 ^ bW)
    (hBits : ∀ s, ∀ jb ∈ colourCl I bW sg xc s, (V s).testBit jb.1 = jb.2)
    (hForms : ∀ c, HVz (colourForm sg c) (fun s => (V s : ℤ)) = 0) :
    ∃ t : ECDLP.L30.IntAssign n,
      ECDLP.L44.IOK (colourTargetInst I I.X) t ∧
      ECDLP.L44.SignOK (colourTargetInst I I.X) sg t ∧
      ECDLP.L44.XB xc t ∧
      (∀ i, positionBox I.X i ((t.P i).1)) ∧
      (∀ s, colourFromInt I I.X sg t s = (V s : ℤ)) := by
  obtain ⟨t, hIOK, hSign, hXB, hPos, hView⟩ :=
    colourInteger_to_intAssign I bW sg xc V hB hXleP hlt hcv0 hcv hoff hBits hForms
  let W₁ : ColourSlot n → ℤ := fun s => (V s : ℤ)
  let W₂ : ColourSlot n → ℤ := colourFromInt I I.X sg t
  have hCl := (colourCl_iff I bW sg xc V hlt hcv hoff).1 hBits
  rcases hCl with ⟨hConstNat, _hTg, _hXBits, hOffsetNat⟩
  have hOne₁ : W₁ (.base (.cst .one)) = 1 := by
    simp [W₁, hConstNat .one, Inst.cv]
  have hOne₂ : W₂ (.base (.cst .one)) = 1 := by
    simp [W₂, colourFromInt, ECDLP.L44.Vt, colourTargetInst, Inst.cv]
  have hBound₁ : W₁ (.base (.cst .cX)) = (I.X : ℤ) := by
    simp [W₁, hConstNat .cX, Inst.cv]
  have hBound₂ : W₂ (.base (.cst .cX)) = (I.X : ℤ) := by
    simp [W₂, colourFromInt, Inst.cv]
  have hOffset₁ : ∀ i, W₁ (.offsetX i) = (colourOffset I.X i : ℤ) := by
    intro i
    simp [W₁, hOffsetNat i]
  have hOffset₂ : ∀ i, W₂ (.offsetX i) = (colourOffset I.X i : ℤ) := by
    intro i
    simp [W₂, colourFromInt]
  have hForms₂ : ∀ c, HVz (colourForm sg c) W₂ = 0 :=
    colourFromInt_forms_zero I I.X sg t hIOK hSign hPos
  have hView₂ : colourTargetView I.X W₂ =
      ECDLP.L44.Vt (colourTargetInst I I.X) sg t :=
    colourTargetView_fromInt I I.X sg t
  have hSameView : colourTargetView I.X W₁ = colourTargetView I.X W₂ :=
    hView.trans hView₂.symm
  have hEq := colourValuation_ext_of_forms I.X sg W₁ W₂
    hOne₁ hOne₂ hBound₁ hBound₂ hOffset₁ hOffset₂ hForms hForms₂ hSameView
  refine ⟨t, hIOK, hSign, hXB, hPos, ?_⟩
  intro s
  exact (congrFun hEq s).symm

/-- The reverse integer map is an exact left inverse of the ordinary view. -/
theorem colourFromInt_decode (I : Inst) (B : ℕ)
    (sg : Fin (n + 1) → Sg) (t : ECDLP.L30.IntAssign n) :
    ECDLP.L44.tOf (colourTargetView B (colourFromInt I B sg t)) = t := by
  rw [colourTargetView_fromInt]
  exact ECDLP.L44.tOf_Vt (colourTargetInst I B) sg t

/-- Nonnegativity of the reverse coloured valuation. The enlarged bound must
fit below p so that both auxiliary p-range slacks are nonnegative. -/
theorem colourFromInt_nonneg (I : Inst) (B : ℕ)
    (sg : Fin (n + 1) → Sg) (t : ECDLP.L30.IntAssign n)
    (hIOK : ECDLP.L44.IOK (colourTargetInst I B) t)
    (hVtNN : ∀ s, 0 ≤ ECDLP.L44.Vt (colourTargetInst I B) sg t s)
    (hXleP : colourTargetBound B ≤ I.p)
    (hPos : ∀ i, positionBox B i ((t.P i).1)) :
    ∀ s, 0 ≤ colourFromInt I B sg t s := by
  intro s
  cases s with
  | base s =>
    cases s with
    | v a =>
      cases a with
      | x i =>
        have h := (hPos i).1
        exact le_trans (by positivity : 0 ≤ (colourOffset B i : ℤ)) h
      | _ =>
        simpa [colourFromInt] using hVtNN (.v a)
    | sl a =>
      cases a with
      | x i =>
        have hz := (colour_box_iff B i
          ((t.P i).1 - (colourOffset B i : ℤ))).1 (by
            have heq : ((t.P i).1 - (colourOffset B i : ℤ)) +
                (colourOffset B i : ℤ) = (t.P i).1 := by
              have hlo := (hPos i).1
              omega
            simpa [heq] using hPos i)
        rcases hz with ⟨_hz0, hzB⟩
        simp only [colourFromInt]
        omega
      | _ =>
        simpa [colourFromInt] using hVtNN (.sl a)
    | cst c =>
      cases c with
      | cX => simp [colourFromInt]; positivity
      | _ => simpa [colourFromInt] using hVtNN (.cst c)
    | u i => simpa [colourFromInt] using hVtNN (.u i)
    | tg i => simpa [colourFromInt] using hVtNN (.tg i)
  | actualX i =>
    have h := (hPos i).1
    exact le_trans (by positivity : 0 ≤ (colourOffset B i : ℤ)) h
  | offsetX i =>
    simp [colourFromInt, colourOffset]
    positivity
  | actualSlack i =>
    have hx := (hIOK.1 i).2.1
    have hp : (colourTargetBound B : ℤ) ≤ (I.p : ℤ) := by exact_mod_cast hXleP
    simp [colourFromInt]
    omega
  | offsetSlack i =>
    have ho := (hPos i).1
    have hx := (hIOK.1 i).2.1
    have hp : (colourTargetBound B : ℤ) ≤ (I.p : ℤ) := by exact_mod_cast hXleP
    have hxP : (t.P i).1 < (I.p : ℤ) := lt_of_lt_of_le hx hp
    have hoP : (colourOffset B i : ℤ) < (I.p : ℤ) := lt_of_le_of_lt ho hxP
    simp [colourFromInt]
    omega

/--
Reverse half of the bit-level witness bridge. It turns an ordinary `IntAssign`
with the positional-box predicate back into a natural coloured valuation. The
explicit width premise `hColourLt` is the exact finite-register bound needed by
`colourCl`; no unproved claim about the auxiliary registers' bit length is hidden.
-/
theorem colourIntAssign_to_colourInteger (I : Inst) (bW : ℕ)
    (sg : Fin (n + 1) → Sg) (xc : Fin (n + 1) → List (ℕ × Bool))
    (t : ECDLP.L30.IntAssign n)
    (hIOK : ECDLP.L44.IOK (colourTargetInst I I.X) t)
    (hSign : ECDLP.L44.SignOK (colourTargetInst I I.X) sg t)
    (hXB : ECDLP.L44.XB xc t)
    (hXleP : colourTargetBound I.X ≤ I.p)
    (hPos : ∀ i, positionBox I.X i ((t.P i).1))
    (hVtNN : ∀ s, 0 ≤ ECDLP.L44.Vt (colourTargetInst I I.X) sg t s)
    (hColourLt : ∀ s, colourFromInt I I.X sg t s < (2 ^ bW : ℤ))
    (hcv : ∀ c, (I.cv c).toNat < 2 ^ bW)
    (hoff : ∀ i, colourOffset I.X i < 2 ^ bW) :
    ∃ V : ColourSlot n → ℕ,
      (∀ s, V s < 2 ^ bW) ∧
      (∀ s, ∀ jb ∈ colourCl I bW sg xc s, (V s).testBit jb.1 = jb.2) ∧
      (∀ c, HVz (colourForm sg c) (fun s => (V s : ℤ)) = 0) ∧
      (∀ s, (V s : ℤ) = colourFromInt I I.X sg t s) := by
  let W : ColourSlot n → ℤ := colourFromInt I I.X sg t
  have hNN : ∀ s, 0 ≤ W s := by
    intro s
    exact colourFromInt_nonneg I I.X sg t hIOK hVtNN hXleP hPos s
  let V : ColourSlot n → ℕ := fun s => (W s).toNat
  have hlt : ∀ s, V s < 2 ^ bW := by
    intro s
    have h := hColourLt s
    rw [← Int.toNat_of_nonneg (hNN s)] at h
    exact_mod_cast h
  have hBaseConst : ∀ c, W (.base (.cst c)) = I.cv c := by
    intro c
    cases c <;> simp [W, colourFromInt, ECDLP.L44.Vt,
      colourTargetInst, colourTargetBound, Inst.cv]
  have hTg : ∀ i, sg i = .none → V (.base (.tg i)) = 0 := by
    intro i hi
    simp [W, V, colourFromInt, ECDLP.L44.Vt, ECDLP.L44.tgv, hi,
      colourTargetInst, Inst.cv]
  have hXBits : ∀ i, ∀ jb ∈ xc i, (V (.actualX i)).testBit jb.1 = jb.2 := by
    intro i jb hjb
    have h := hXB i jb hjb
    simpa [W, V, colourFromInt] using h
  have hOffset : ∀ i, V (.offsetX i) = colourOffset I.X i := by
    intro i
    simp [W, V, colourFromInt, Int.toNat_natCast]
  have hConstNat : ∀ c, V (.base (.cst c)) = (I.cv c).toNat := by
    intro c
    exact congrArg Int.toNat (hBaseConst c)
  have hCl : ∀ s, ∀ jb ∈ colourCl I bW sg xc s, (V s).testBit jb.1 = jb.2 :=
    (colourCl_iff I bW sg xc V hlt hcv hoff).2
      ⟨hConstNat, hTg, hXBits, hOffset⟩
  have hFormsW := colourFromInt_forms_zero I I.X sg t hIOK hSign hPos
  have hNatCast : ∀ s, (V s : ℤ) = W s := by
    intro s
    exact Int.toNat_of_nonneg (hNN s)
  have hForms : ∀ c, HVz (colourForm sg c) (fun s => (V s : ℤ)) = 0 := by
    intro c
    have heq : (fun s => (V s : ℤ)) = W := funext hNatCast
    rw [heq]
    exact hFormsW c
  exact ⟨V, hlt, hCl, hForms, hNatCast⟩

/-- Integer → bounded coloured registers → ordinary integer assignment is an
exact round trip. This packages the finite-register reconstruction with the
left-inverse lemma above. -/
theorem colourIntAssign_to_colourInteger_roundtrip (I : Inst) (bW : ℕ)
    (sg : Fin (n + 1) → Sg) (xc : Fin (n + 1) → List (ℕ × Bool))
    (t : ECDLP.L30.IntAssign n)
    (hIOK : ECDLP.L44.IOK (colourTargetInst I I.X) t)
    (hSign : ECDLP.L44.SignOK (colourTargetInst I I.X) sg t)
    (hXB : ECDLP.L44.XB xc t)
    (hXleP : colourTargetBound I.X ≤ I.p)
    (hPos : ∀ i, positionBox I.X i ((t.P i).1))
    (hVtNN : ∀ s, 0 ≤ ECDLP.L44.Vt (colourTargetInst I I.X) sg t s)
    (hColourLt : ∀ s, colourFromInt I I.X sg t s < (2 ^ bW : ℤ))
    (hcv : ∀ c, (I.cv c).toNat < 2 ^ bW)
    (hoff : ∀ i, colourOffset I.X i < 2 ^ bW) :
    ∃ V : ColourSlot n → ℕ,
      (∀ s, V s < 2 ^ bW) ∧
      (∀ s, ∀ jb ∈ colourCl I bW sg xc s, (V s).testBit jb.1 = jb.2) ∧
      (∀ c, HVz (colourForm sg c) (fun s => (V s : ℤ)) = 0) ∧
      ECDLP.L44.tOf (colourTargetView I.X (fun s => (V s : ℤ))) = t := by
  obtain ⟨V, hlt, hBits, hForms, hCast⟩ :=
    colourIntAssign_to_colourInteger I bW sg xc t hIOK hSign hXB hXleP
      hPos hVtNN hColourLt hcv hoff
  have hIntVal : (fun s => (V s : ℤ)) = colourFromInt I I.X sg t :=
    funext hCast
  refine ⟨V, hlt, hBits, hForms, ?_⟩
  rw [hIntVal, colourTargetView_fromInt]
  exact ECDLP.L44.tOf_Vt (colourTargetInst I I.X) sg t

/-- The original efficient parameters remain valid: no coefficient has grown under the
register-based encoding, so every restricted coloured form has SizeOK with ring multiplier 5. -/
theorem colour_sizeOK (Z : ℕ) (hZ : 1 ≤ Z) (sg : Fin (n + 1) → Sg) :
    ∃ N0 : NPar, 1 ≤ N0.b ∧ Z ≤ N0.b * 2 ^ N0.k ∧ N0.b ≤ 2 ^ N0.k ∧
      2 ^ N0.k * 2 ^ N0.k ≤ 16 * Z ∧
      ∀ c : ColourCn n,
        (ECDLP.L54.NP N0 (fun _ : ColourCn n => 5) c).SizeOK
          (colourRestrict (colourForm sg c)) := by
  obtain ⟨N0, hb, hZb, hbD, hD2, hM, hA, hSize⟩ := ECDLP.L57.par_efficient Z hZ
  refine ⟨N0, hb, hZb, hbD, hD2, ?_⟩
  intro c
  have hm := colourForm_mass_le sg c
  have hm' : 2 * (colourRestrict (colourForm sg c)).mass ≤ 12 := by
    rw [colourRestrict_mass]
    omega
  refine ⟨?_, hA, ?_⟩
  · change 1 ≤ 2 ^ N0.k * 5
    exact hM
  · change 2 * ((colourRestrict (colourForm sg c)).mass *
        (2 ^ N0.k * (2 ^ N0.b * 2 ^ N0.b))) ≤ 2 ^ (2 ^ N0.k * 5)
    calc
      2 * ((colourRestrict (colourForm sg c)).mass *
          (2 ^ N0.k * (2 ^ N0.b * 2 ^ N0.b))) =
        (2 * (colourRestrict (colourForm sg c)).mass) *
          (2 ^ N0.k * (2 ^ N0.b * 2 ^ N0.b)) := by ring
      _ ≤ 12 * (2 ^ N0.k * (2 ^ N0.b * 2 ^ N0.b)) :=
        Nat.mul_le_mul_right _ hm'
      _ ≤ 2 ^ (2 ^ N0.k * 5) := hSize

/-- Numerical constants for applying `edgeNet_engine_fits` to the coloured family.
Here m=n+1, nmax=12, occmax=21m, beta=1, omega=5, kappa=21, nu=16, theta=12. -/
theorem colour_Wsum_coefficient :
    21 * 16 * (4 * 12 * (1 + 5 + 5) + 12 * (5 + 4)) = 213696 := by norm_num

theorem colour_Cw_identity (m : ℕ) :
    ((21 * m + 1) * (1 + 1) + (12 + 3) * (5 + 4)) = 42 * m + 137 := by ring

theorem colour_GP_coefficient (m : ℕ) :
    213696 * m + 12 * (42 * m + 137) = 214200 * m + 1644 := by ring

/-- The restricted family can be passed directly to the existing edge network. -/
def colourFamilyFin (sg : Fin (n + 1) → Sg) {K : ℕ}
    (e : ColourCn n ≃ Fin K) (c : Fin K) :
    Form (ColourUsed sg (e.symm c)) :=
  colourFamily sg e c

def colourPhi (sg : Fin (n + 1) → Sg) {K : ℕ} (e : ColourCn n ≃ Fin K)
    (c : Fin K) (s : ColourUsed sg (e.symm c)) : ColourSlot n := s.1

def colourOK (N0 : NPar) (C : ColourSlot n → List (ℕ × Bool)) :
    ColourSlot n → Fin N0.A → Dg N0 → Prop :=
  fun i s d => ECDLP.L44.okC N0 C i s d

/-- The actual PForced edge network whose count is the coloured relation system. -/
def colourEdgeNet {K : ℕ} (N0 : NPar) (w : Fin K → ℕ)
    (sg : Fin (n + 1) → Sg) (C : ColourSlot n → List (ℕ × Bool))
    (e : ColourCn n ≃ Fin K) :=
  ECDLP.L56.edgeNet (w := w)
    (colourPhi sg e)
    (colourFamilyFin sg e)
    (colourOK N0 C)

/-- Exact count semantics of the coloured network. This is the generic L56 theorem
specialized to the register-based coloured forms. -/
theorem colour_edge_value {K g : ℕ} (N0 : NPar) (w : Fin K → ℕ)
    (sg : Fin (n + 1) → Sg) (C : ColourSlot n → List (ℕ × Bool))
    (e : ColourCn n ≃ Fin K)
    (hS : ∀ c, (ECDLP.L54.NP N0 w c).SizeOK (colourFamilyFin sg e c))
    (hb : 1 ≤ N0.b)
    (eg : ECDLP.L54.CG ColourSlot (fun c => ColourUsed sg (e.symm c)) N0.A ≃ Fin g) :
    (((colourEdgeNet N0 w sg C e).toGNet).toNet eg).value =
      ((univ.filter fun d : ColourSlot n → Fin N0.A → Dg N0 =>
        (∀ i s, colourOK N0 C i s (d i s)) ∧
          ∀ c, (ECDLP.L54.NP N0 w c).Holds (colourFamilyFin sg e c)
            ((ECDLP.L54.NP N0 w c).dgOf (fun j => d (colourPhi sg e c j)))).card : ℤ) := by
  exact ECDLP.L56.edge_value (w := w) (colourPhi sg e) (colourFamilyFin sg e)
    (colourOK N0 C) hS hb eg

/-- Engine-interface theorem for the coloured network. It has the same O(m L)
size scale as the uncoloured construction, with the constants shown explicitly. -/
theorem colour_edge_engine_fits {K G g L : ℕ} (N0 : NPar) (w : Fin K → ℕ)
    (sg : Fin (n + 1) → Sg) (C : ColourSlot n → List (ℕ × Bool))
    (e : ColourCn n ≃ Fin K)
    (hw : ∀ c, w c ≤ 5)
    (hb : N0.b ≤ 2 ^ N0.k)
    (hDL : 2 ^ N0.k * 2 ^ N0.k ≤ 16 * L)
    (hG : 0 < G) (hG4 : G ^ 4 ≤ L)
    (hS : ∀ c, (ECDLP.L54.NP N0 w c).SizeOK (colourFamilyFin sg e c))
    (hb1 : 1 ≤ N0.b)
    (eg : ECDLP.L54.CG ColourSlot (fun c => ColourUsed sg (e.symm c)) N0.A ≃ Fin g) :
    ∃ χ : Fin g → Fin G,
      ((((colourEdgeNet N0 w sg C e).toGNet).toNet eg).coarsen χ).Fits
        (213696 * (n + 1) * L / G +
          (42 * (n + 1) + 137) * (N0.A * 2 ^ N0.k)) ∧
      ((((colourEdgeNet N0 w sg C e).toGNet).toNet eg).coarsen χ).total ≤
        213696 * (n + 1) * L ∧
      G * (213696 * (n + 1) * L / G +
          (42 * (n + 1) + 137) * (N0.A * 2 ^ N0.k)) ≤
        (214200 * (n + 1) + 1644) * L ∧
      ((((colourEdgeNet N0 w sg C e).toGNet).toNet eg).coarsen χ).value =
        ((univ.filter fun d : ColourSlot n → Fin N0.A → Dg N0 =>
          (∀ i s, colourOK N0 C i s (d i s)) ∧
            ∀ c, (ECDLP.L54.NP N0 w c).Holds (colourFamilyFin sg e c)
              ((ECDLP.L54.NP N0 w c).dgOf (fun j => d (colourPhi sg e c j)))).card : ℤ) := by
  classical
  let F : ∀ c : Fin K, Form (ColourUsed sg (e.symm c)) := colourFamilyFin sg e
  let phi : ∀ c : Fin K, ColourUsed sg (e.symm c) → ColourSlot n := colourPhi sg e
  let ok : ColourSlot n → Fin N0.A → Dg N0 → Prop := colourOK N0 C
  have hn : ∀ c, Fintype.card (ColourUsed sg (e.symm c)) ≤ 12 :=
    fun c => colourUsed_card sg (e.symm c)
  have hK0 : Fintype.card (ColourCn n) = K := by
    exact Fintype.card_congr e
  have hK : K ≤ 21 * (n + 1) := by
    rw [← hK0]
    exact colourCn_card_le
  have hocc : ∀ i, ECDLP.L57.occ (ιc := fun c : Fin K => ColourUsed sg (e.symm c)) phi i ≤
      21 * (n + 1) := by
    intro i
    exact (ECDLP.L57.occ_le_K phi (fun c => Subtype.val_injective) i).trans hK
  have htheta : 4 * 16 ^ 3 ≤ 12 ^ 4 := by norm_num
  obtain ⟨χ, hFit, hTotal, hGP, hValue⟩ := ECDLP.L57.edgeNet_engine_fits
    (w := w) phi F ok
    12 (21 * (n + 1)) 1 5 21 16 12 (n + 1) L G
    hn hocc hw (by omega) hDL hK htheta hG hG4 hS hb1 eg
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · simpa [colourEdgeNet, colourFamilyFin, colourPhi, colourOK, F, phi, ok,
      colour_Wsum_coefficient, colour_Cw_identity] using hFit
  · simpa [colourEdgeNet, colourFamilyFin, colourPhi, colourOK, F, phi, ok,
      colour_Wsum_coefficient] using hTotal
  · simpa [colourEdgeNet, colourFamilyFin, colourPhi, colourOK, F, phi, ok,
      colour_Wsum_coefficient, colour_Cw_identity, colour_GP_coefficient] using hGP
  · simpa [colourEdgeNet, colourFamilyFin, colourPhi, colourOK, F, phi, ok] using hValue

end ECDLP.L57Colour
end
