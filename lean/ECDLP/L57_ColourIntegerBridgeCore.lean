import ECDLP.L57_ColourBridgeSupport

/-!
# Position-coloured integer witness bridge (core-only module)

This module isolates the two-way transfer between the position-coloured
register valuation and the enlarged-bound L44 `IntAssign` witness.
It intentionally excludes the L54/L56/L57 edge-network construction and its
size/engine theorems. Those are a separate later stage.

The position blocks are zero-based and disjoint:
`T_i = [i*B, (i+1)*B)`, so the valid coordinate `x = 0` is retained.

Static restructuring note: the original monolithic V3 imported the entire
L57 concrete edge engine. This core depends on the L44 form vocabulary and
the minimal bridge support module; it avoids the `L44_Corr -> L30_Final ->
L30_Chain -> L30_Step` dependency branch.
-/

noncomputable section
namespace ECDLP.L57Colour

open Finset Factoring.Aux ECDLP.L30 ECDLP.L34 ECDLP.L44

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

/-- Relabel an old x-coordinate on equations other than its original range
identity.  This helper is independent of the identity index. -/
def colourLiftNonRange : Slot n → ColourSlot n
  | .v (.x i) => .actualX i
  | s => .base s

/-- On the old x-range equation we retain the base x-slot, which is z_i in
[0,B).  Every other constructor is listed explicitly: avoiding a wildcard
branch here keeps reduction stable when the identity index is eliminated in
`colourOldForm_target_eval`. -/
def colourLift (c : Cn n) : Slot n → ColourSlot n
  | s =>
      match c with
      | .rng _ => .base s
      | .uEq _ => colourLiftNonRange s
      | .curve _ => colourLiftNonRange s
      | .s0x => colourLiftNonRange s
      | .s0y => colourLiftNonRange s
      | .sRx => colourLiftNonRange s
      | .sRy => colourLiftNonRange s
      | .e0 _ => colourLiftNonRange s
      | .e1 _ => colourLiftNonRange s
      | .e2 _ => colourLiftNonRange s
      | .e3 _ => colourLiftNonRange s
      | .sign _ => colourLiftNonRange s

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
    (hoff : ∀ i : Fin (n + 1), colourOffset I.X i < 2 ^ bW) :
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
      exact (ECDLP.L44.pin_iff (hlt (.offsetX i)) (hoff i)).1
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
    (hoff : ∀ i : Fin (n + 1), colourOffset I.X i < 2 ^ bW)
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
  ring_nf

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
  ring_nf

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
  ring_nf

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
  simp [colourForm, colourFormL, formF, colourOldView, HVz_mkF]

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
  { I with X := colourTargetBound (n := n) B }

/-- Reconstruct the ordinary L44 slot valuation from a coloured valuation.
The actual coordinate is used for every ordinary equation; its ordinary range slack
is reconstructed from the enlarged bound instead of reusing the base-box slack. -/
def colourTargetView (B : ℕ) (W : ColourSlot n → ℤ) : Slot n → ℤ
  | .v (.x i) => W (.actualX i)
  | .sl (.x i) => (colourTargetBound (n := n) B : ℤ) - 1 - W (.actualX i)
  | .cst .cX => colourTargetBound (n := n) B
  | s => W (.base s)

@[simp] theorem colourTargetView_x (B : ℕ) (W : ColourSlot n → ℤ)
    (i : Fin (n + 1)) :
    colourTargetView B W (.v (.x i)) = W (.actualX i) := rfl

@[simp] theorem colourTargetView_x_sl (B : ℕ) (W : ColourSlot n → ℤ)
    (i : Fin (n + 1)) :
    colourTargetView B W (.sl (.x i)) =
      (colourTargetBound (n := n) B : ℤ) - 1 - W (.actualX i) := rfl

@[simp] theorem colourTargetView_cX (B : ℕ) (W : ColourSlot n → ℤ) :
    colourTargetView B W (.cst .cX) = (colourTargetBound (n := n) B : ℤ) := rfl

theorem colourTargetView_constants (I : Inst) (B : ℕ) (W : ColourSlot n → ℤ)
    (hBaseConst : ∀ c, W (.base (.cst c)) = I.cv c) :
    ∀ c, colourTargetView B W (.cst c) = (colourTargetInst (n := n) I B).cv c := by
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
    | y i => exact hBase (.v (.y i))
    | sx i => exact hBase (.v (.sx i))
    | sy i => exact hBase (.v (.sy i))
    | w i => exact hBase (.v (.w i))
    | l i => exact hBase (.v (.l i))
    | qc i => exact hBase (.v (.qc i))
    | q0 i => exact hBase (.v (.q0 i))
    | q1 i => exact hBase (.v (.q1 i))
    | q2 i => exact hBase (.v (.q2 i))
    | q3 i => exact hBase (.v (.q3 i))
  | sl a =>
    cases a with
    | x i =>
      have hi : i.val + 1 ≤ n + 1 := Nat.succ_le_of_lt i.isLt
      have hm : (i.val + 1) * B ≤ (n + 1) * B := Nat.mul_le_mul_right B hi
      have hu : W (.actualX i) < (((n + 1) * B : ℕ) : ℤ) :=
        (hBox i).2.trans_le (by exact_mod_cast hm)
      simp only [colourTargetView, colourTargetBound]
      omega
    | y i => exact hBase (.sl (.y i))
    | sx i => exact hBase (.sl (.sx i))
    | sy i => exact hBase (.sl (.sy i))
    | w i => exact hBase (.sl (.w i))
    | l i => exact hBase (.sl (.l i))
    | qc i => exact hBase (.sl (.qc i))
    | q0 i => exact hBase (.sl (.q0 i))
    | q1 i => exact hBase (.sl (.q1 i))
    | q2 i => exact hBase (.sl (.q2 i))
    | q3 i => exact hBase (.sl (.q3 i))
  | u i => exact hBase (.u i)
  | tg i => exact hBase (.tg i)
  | cst c =>
    cases c with
    | cX =>
        simp only [colourTargetView, colourTargetBound]
        exact_mod_cast (Nat.zero_le ((n + 1) * B))
    | one => exact hBase (.cst .one)
    | cp => exact hBase (.cst .cp)
    | ca => exact hBase (.cst .ca)
    | cb => exact hBase (.cst .cb)
    | cOp => exact hBase (.cst .cOp)
    | cN => exact hBase (.cst .cN)
    | cRx => exact hBase (.cst .cRx)
    | cRy => exact hBase (.cst .cRy)
    | cc0 => exact hBase (.cst .cc0)
    | cc1 => exact hBase (.cst .cc1)

/-- For every old identity except the old x-range identity, the relabelled
coloured form is exactly the ordinary form evaluated on `colourTargetView`.
The x-range identity is intentionally handled by the reconstructed slack. -/
theorem colourOldForm_target_eval (sg : Fin (n + 1) → Sg) (B : ℕ)
    (c : Cn n) (W : ColourSlot n → ℤ)
    (hNoXRange : ∀ i, c ≠ .rng (.x i)) :
    HVz (colourForm sg (.old c)) W =
      HVz (formF sg c) (colourTargetView B W) := by
  rw [colourOldForm_eval]
  -- Split every constructor explicitly.  A catch-all branch leaves the
  -- dependent match in `colourLift` stuck behind an unresolved constructor.
  cases c with
  | rng a =>
      cases a with
      | x i => exact False.elim (hNoXRange i rfl)
      | y i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
          formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
      | sx i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
          formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
      | sy i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
          formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
      | w i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
          formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
      | l i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
          formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
      | qc i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
          formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
      | q0 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
          formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
      | q1 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
          formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
      | q2 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
          formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
      | q3 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
          formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
  | uEq i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
  | curve i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
  | s0x => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
  | s0y => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
  | sRx => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
  | sRy => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
  | e0 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
  | e1 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
  | e2 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
  | e3 i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf
  | sign i => simp [colourOldView, colourLift, colourTargetView, colourTargetBound,
      formF, formL, tailT, bnd, HVz_mkF] <;> ring_nf

/-- The ordinary x-range identity is automatic on the reconstructed view:
its slack is `X_big - 1 - actualX`. -/
theorem colourTargetXRange_zero (sg : Fin (n + 1) → Sg) (B : ℕ)
    (i : Fin (n + 1)) (W : ColourSlot n → ℤ)
    (hOne : W (.base (.cst .one)) = 1) :
    HVz (formF sg (.rng (.x i))) (colourTargetView B W) = 0 := by
  simp [formF, formL, HVz_mkF, colourTargetView, colourTargetBound, bnd, hOne]
    <;> ring_nf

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
    (hXleP : colourTargetBound (n := n) I.X ≤ I.p)
    (hlt : ∀ s, V s < 2 ^ bW)
    (hcv0 : ∀ c, 0 ≤ I.cv c)
    (hcv : ∀ c, (I.cv c).toNat < 2 ^ bW)
    (hoff : ∀ i : Fin (n + 1), colourOffset I.X i < 2 ^ bW)
    (hBits : ∀ s, ∀ jb ∈ colourCl I bW sg xc s, (V s).testBit jb.1 = jb.2)
    (hForms : ∀ c, HVz (colourForm sg c) (fun s => (V s : ℤ)) = 0) :
    ∃ t : ECDLP.L30.IntAssign n,
      ECDLP.L44.IOK (colourTargetInst (n := n) I I.X) t ∧
      ECDLP.L44.SignOK (colourTargetInst (n := n) I I.X) sg t ∧
      ECDLP.L44.XB xc t ∧
      (∀ i, positionBox I.X i ((t.P i).1)) ∧
      colourTargetView I.X (fun s => (V s : ℤ)) =
        ECDLP.L44.Vt (colourTargetInst (n := n) I I.X) sg t := by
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
  have hWConst : ∀ c, W' (.cst c) = (colourTargetInst (n := n) I I.X).cv c :=
    colourTargetView_constants I I.X W hBaseConst
  have hTg : ∀ i, sg i = .none → W' (.tg i) = 0 := by
    intro i hi
    simp [W', colourTargetView, W, hTgNat i hi]
  have hTargetForms : ∀ c, HVz (formF sg c) W' = 0 :=
    colourTargetForms_zero sg I.X W hOne hForms
  obtain ⟨hIOK, hSign, hView⟩ :=
    ECDLP.L44.corr_bwd (colourTargetInst (n := n) I I.X) sg W' hWNN hWConst hTg hTargetForms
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
  | .base s => ECDLP.L44.Vt (colourTargetInst (n := n) I B) sg t s
  | .actualX i => (t.P i).1
  | .offsetX i => (colourOffset B i : ℤ)
  | .actualSlack i => (I.p : ℤ) - 1 - (t.P i).1
  | .offsetSlack i => (I.p : ℤ) - 1 - (colourOffset B i : ℤ)

/-- The reconstructed ordinary view of `colourFromInt` is exactly the
canonical L44 valuation. -/
theorem colourTargetView_fromInt (I : Inst) (B : ℕ)
    (sg : Fin (n + 1) → Sg) (t : ECDLP.L30.IntAssign n) :
    colourTargetView B (colourFromInt I B sg t) =
      ECDLP.L44.Vt (colourTargetInst (n := n) I B) sg t := by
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
    (hIOK : ECDLP.L44.IOK (colourTargetInst (n := n) I B) t)
    (hSign : ECDLP.L44.SignOK (colourTargetInst (n := n) I B) sg t)
    (hPos : ∀ i, positionBox B i ((t.P i).1)) :
    ∀ c, HVz (colourForm sg c) (colourFromInt I B sg t) = 0 := by
  let W : ColourSlot n → ℤ := colourFromInt I B sg t
  have hOne : W (.base (.cst .one)) = 1 := by
    simp [W, colourFromInt, ECDLP.L44.Vt, colourTargetInst, Inst.cv]
  have hView : colourTargetView B W =
      ECDLP.L44.Vt (colourTargetInst (n := n) I B) sg t :=
    colourTargetView_fromInt I B sg t
  intro c
  cases c with
  | old c =>
    by_cases hx : ∃ i, c = .rng (.x i)
    · rcases hx with ⟨i, rfl⟩
      simp [W, colourForm, colourFormL, colourLift, colourRangeTerms,
        colourFromInt, ECDLP.L44.Vt, ECDLP.L44.Var.get,
        colourTargetInst, colourTargetBound, Inst.cv, ECDLP.L44.bnd,
        HVz_mkF] <;> ring_nf
    · have hEq := colourOldForm_target_eval sg B c W (by
        intro i hi
        exact hx ⟨i, hi⟩)
      rw [hEq, hView]
      exact ECDLP.L44.corr_fwd (colourTargetInst (n := n) I B) sg t hIOK hSign c
  | shift i =>
    rw [colourShift_eval sg i W hOne]
    simp [W, colourFromInt] <;> ring_nf
  | actualRange i =>
    rw [colourActualRange_eval sg i W hOne]
    simp [W, colourFromInt, ECDLP.L44.Vt, colourTargetInst, Inst.cv] <;> ring_nf
  | offsetRange i =>
    rw [colourOffsetRange_eval sg i W hOne]
    simp [W, colourFromInt, ECDLP.L44.Vt, colourTargetInst, Inst.cv] <;> ring_nf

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
    (hXleP : colourTargetBound (n := n) I.X ≤ I.p)
    (hlt : ∀ s, V s < 2 ^ bW)
    (hcv0 : ∀ c, 0 ≤ I.cv c)
    (hcv : ∀ c, (I.cv c).toNat < 2 ^ bW)
    (hoff : ∀ i : Fin (n + 1), colourOffset I.X i < 2 ^ bW)
    (hBits : ∀ s, ∀ jb ∈ colourCl I bW sg xc s, (V s).testBit jb.1 = jb.2)
    (hForms : ∀ c, HVz (colourForm sg c) (fun s => (V s : ℤ)) = 0) :
    ∃ t : ECDLP.L30.IntAssign n,
      ECDLP.L44.IOK (colourTargetInst (n := n) I I.X) t ∧
      ECDLP.L44.SignOK (colourTargetInst (n := n) I I.X) sg t ∧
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
      ECDLP.L44.Vt (colourTargetInst (n := n) I I.X) sg t :=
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
  exact ECDLP.L44.tOf_Vt (colourTargetInst (n := n) I B) sg t

/-- Nonnegativity of the reverse coloured valuation. The enlarged bound must
fit below p so that both auxiliary p-range slacks are nonnegative. -/
theorem colourFromInt_nonneg (I : Inst) (B : ℕ)
    (sg : Fin (n + 1) → Sg) (t : ECDLP.L30.IntAssign n)
    (hIOK : ECDLP.L44.IOK (colourTargetInst (n := n) I B) t)
    (hVtNN : ∀ s, 0 ≤ ECDLP.L44.Vt (colourTargetInst (n := n) I B) sg t s)
    (hXleP : colourTargetBound (n := n) B ≤ I.p)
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
        change 0 ≤ (t.P i).1 - (colourOffset B i : ℤ)
        omega
      | y i => simpa [colourFromInt] using hVtNN (.v (.y i))
      | sx i => simpa [colourFromInt] using hVtNN (.v (.sx i))
      | sy i => simpa [colourFromInt] using hVtNN (.v (.sy i))
      | w i => simpa [colourFromInt] using hVtNN (.v (.w i))
      | l i => simpa [colourFromInt] using hVtNN (.v (.l i))
      | qc i => simpa [colourFromInt] using hVtNN (.v (.qc i))
      | q0 i => simpa [colourFromInt] using hVtNN (.v (.q0 i))
      | q1 i => simpa [colourFromInt] using hVtNN (.v (.q1 i))
      | q2 i => simpa [colourFromInt] using hVtNN (.v (.q2 i))
      | q3 i => simpa [colourFromInt] using hVtNN (.v (.q3 i))
    | sl a =>
      cases a with
      | x i =>
        have heq : ((t.P i).1 - (colourOffset B i : ℤ)) +
            (colourOffset B i : ℤ) = (t.P i).1 := by ring
        have hbox : positionBox B i
            (((t.P i).1 - (colourOffset B i : ℤ)) +
              (colourOffset B i : ℤ)) := by
          rw [heq]
          exact hPos i
        have hz := (colour_box_iff B i
          ((t.P i).1 - (colourOffset B i : ℤ))).2 hbox
        rcases hz with ⟨_hz0, hzB⟩
        simp only [colourFromInt]
        omega
      | y i => simpa [colourFromInt] using hVtNN (.sl (.y i))
      | sx i => simpa [colourFromInt] using hVtNN (.sl (.sx i))
      | sy i => simpa [colourFromInt] using hVtNN (.sl (.sy i))
      | w i => simpa [colourFromInt] using hVtNN (.sl (.w i))
      | l i => simpa [colourFromInt] using hVtNN (.sl (.l i))
      | qc i => simpa [colourFromInt] using hVtNN (.sl (.qc i))
      | q0 i => simpa [colourFromInt] using hVtNN (.sl (.q0 i))
      | q1 i => simpa [colourFromInt] using hVtNN (.sl (.q1 i))
      | q2 i => simpa [colourFromInt] using hVtNN (.sl (.q2 i))
      | q3 i => simpa [colourFromInt] using hVtNN (.sl (.q3 i))
    | cst c =>
      cases c with
      | cX =>
          simp only [colourFromInt]
          exact_mod_cast (Nat.zero_le B)
      | one => simpa [colourFromInt] using hVtNN (.cst .one)
      | cp => simpa [colourFromInt] using hVtNN (.cst .cp)
      | ca => simpa [colourFromInt] using hVtNN (.cst .ca)
      | cb => simpa [colourFromInt] using hVtNN (.cst .cb)
      | cOp => simpa [colourFromInt] using hVtNN (.cst .cOp)
      | cN => simpa [colourFromInt] using hVtNN (.cst .cN)
      | cRx => simpa [colourFromInt] using hVtNN (.cst .cRx)
      | cRy => simpa [colourFromInt] using hVtNN (.cst .cRy)
      | cc0 => simpa [colourFromInt] using hVtNN (.cst .cc0)
      | cc1 => simpa [colourFromInt] using hVtNN (.cst .cc1)
    | u i => simpa [colourFromInt] using hVtNN (.u i)
    | tg i => simpa [colourFromInt] using hVtNN (.tg i)
  | actualX i =>
    have h := (hPos i).1
    exact le_trans (by positivity : 0 ≤ (colourOffset B i : ℤ)) h
  | offsetX i =>
    simp [colourFromInt, colourOffset]
    positivity
  | actualSlack i =>
    have hx0 := (hIOK.1 i).2.1
    have hx : (t.P i).1 < (colourTargetBound (n := n) B : ℤ) := by
      simpa [colourTargetInst, colourTargetBound, ECDLP.L44.IOK] using hx0
    have hp : (colourTargetBound (n := n) B : ℤ) ≤ (I.p : ℤ) := by exact_mod_cast hXleP
    have hxP : (t.P i).1 < (I.p : ℤ) := lt_of_lt_of_le hx hp
    simp [colourFromInt]
    omega
  | offsetSlack i =>
    have ho := (hPos i).1
    have hx0 := (hIOK.1 i).2.1
    have hx : (t.P i).1 < (colourTargetBound (n := n) B : ℤ) := by
      simpa [colourTargetInst, colourTargetBound, ECDLP.L44.IOK] using hx0
    have hp : (colourTargetBound (n := n) B : ℤ) ≤ (I.p : ℤ) := by exact_mod_cast hXleP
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
    (hIOK : ECDLP.L44.IOK (colourTargetInst (n := n) I I.X) t)
    (hSign : ECDLP.L44.SignOK (colourTargetInst (n := n) I I.X) sg t)
    (hXB : ECDLP.L44.XB xc t)
    (hXleP : colourTargetBound (n := n) I.X ≤ I.p)
    (hPos : ∀ i, positionBox I.X i ((t.P i).1))
    (hVtNN : ∀ s, 0 ≤ ECDLP.L44.Vt (colourTargetInst (n := n) I I.X) sg t s)
    (hColourLt : ∀ s, colourFromInt I I.X sg t s < (2 ^ bW : ℤ))
    (hcv : ∀ c, (I.cv c).toNat < 2 ^ bW)
    (hoff : ∀ i : Fin (n + 1), colourOffset I.X i < 2 ^ bW) :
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
    have h : W s < (2 ^ bW : ℤ) := by
      simpa [W] using hColourLt s
    have hNat : ((W s).toNat : ℤ) = W s := Int.toNat_of_nonneg (hNN s)
    rw [← hNat] at h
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
    (hIOK : ECDLP.L44.IOK (colourTargetInst (n := n) I I.X) t)
    (hSign : ECDLP.L44.SignOK (colourTargetInst (n := n) I I.X) sg t)
    (hXB : ECDLP.L44.XB xc t)
    (hXleP : colourTargetBound (n := n) I.X ≤ I.p)
    (hPos : ∀ i, positionBox I.X i ((t.P i).1))
    (hVtNN : ∀ s, 0 ≤ ECDLP.L44.Vt (colourTargetInst (n := n) I I.X) sg t s)
    (hColourLt : ∀ s, colourFromInt I I.X sg t s < (2 ^ bW : ℤ))
    (hcv : ∀ c, (I.cv c).toNat < 2 ^ bW)
    (hoff : ∀ i : Fin (n + 1), colourOffset I.X i < 2 ^ bW) :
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
  exact ECDLP.L44.tOf_Vt (colourTargetInst (n := n) I I.X) sg t


end ECDLP.L57Colour
end
