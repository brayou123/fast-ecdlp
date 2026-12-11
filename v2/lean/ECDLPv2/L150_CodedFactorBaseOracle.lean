import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.List.Range
import ECDLPv2.L148_SemaevOracleFoundations

/-!
# L150: deterministic bit-block decoding for the L119 factor-base labels.

This is the first constructive layer of the coded factor-base route.  It
implements the exact big-endian x-coordinate bits followed by the y-sign bit
used by L109, and proves that a valid block decodes to the corresponding
`Fin (2 * B)` label.  It does not yet claim the curve-point table or the
end-to-end L119 oracle; those are deliberately separate obligations.
-/

namespace ECDLPv2.L150

/-- Interpret a little-endian Boolean bit list as a natural number. -/
def decodeBitsLE : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeBitsLE bs

/-- The first `k` low-order bits of `n`, in little-endian order. -/
def bitsLE : Nat → Nat → List Bool
  | _, 0 => []
  | n, k + 1 => n.testBit 0 :: bitsLE (n / 2) k

/-- The recursive low-bit list is exactly the indexed list of low bits. -/
theorem bitsLE_eq_range_map (n k : Nat) :
    bitsLE n k = (List.range k).map (fun i => n.testBit i) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      change n.testBit 0 :: bitsLE (n / 2) k =
        (List.range (k + 1)).map (fun i => n.testBit i)
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Function.comp_def]
      rw [ih (n / 2)]
      simp only [Nat.testBit_succ]

/-- Decode the first `k` low-order bits, provided no significant bit was
    truncated. -/
theorem decodeBitsLE_bitsLE (n k : Nat) (hn : n < 2 ^ k) :
    decodeBitsLE (bitsLE n k) = n := by
  induction k generalizing n with
  | zero =>
      have hn0 : n = 0 := by simpa using hn
      subst n
      rfl
  | succ k ih =>
      have hdiv : n / 2 < 2 ^ k := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
        simpa [pow_succ] using hn
      simp only [bitsLE, decodeBitsLE]
      rw [ih (n / 2) hdiv]
      have hb := Nat.bit_testBit_zero_shiftRight_one n
      simpa [Nat.bit_val, Nat.shiftRight_one, Nat.add_comm] using hb

/-- The exact big-endian x-bit block used by `ECDLP109.encodeDecomposition`.
    The width is fixed by `Nat.size B`, including leading zeroes. -/
def encodeXBits (B x : Nat) : List Bool :=
  (List.range (Nat.size B)).reverse.map (fun j => x.testBit j)

/-- Decode a big-endian bit block by reversing it and interpreting it
    little-endian. -/
def decodeXBits (bits : List Bool) : Nat :=
  decodeBitsLE bits.reverse

/-- Round-trip theorem for a fixed-width big-endian bit block. -/
theorem decodeXBits_encodeXBits (x k : Nat) (hx : x < 2 ^ k) :
    decodeXBits ((List.range k).reverse.map (fun j => x.testBit j)) = x := by
  change decodeBitsLE (((List.range k).reverse.map (fun j => x.testBit j)).reverse) = x
  rw [List.map_reverse, List.reverse_reverse]
  rw [← bitsLE_eq_range_map x k]
  exact decodeBitsLE_bitsLE x k hx

/-- Every natural number is strictly below the power of two selected by
    its binary size. -/
theorem lt_two_pow_size (n : Nat) : n < 2 ^ Nat.size n := by
  induction n using Nat.binaryRec' with
  | zero => simp [Nat.size]
  | bit b n h ih =>
      have hsize : Nat.size (Nat.bit b n) = Nat.size n + 1 := by
        change
          Nat.binaryRec 0 (fun _ _ ih => Nat.succ ih) (Nat.bit b n) =
            Nat.binaryRec 0 (fun _ _ ih => Nat.succ ih) n + 1
        rw [Nat.binaryRec_eq b n (Or.inr h)]
      rw [hsize, Nat.bit_val, pow_succ]
      cases b <;> simp <;> omega

/-- The L109 x-bit block always decodes when the represented x-coordinate
    lies in the factor-base box. -/
theorem decodeXBits_encodeXBits_of_lt (B x : Nat) (hx : x < B) :
    decodeXBits (encodeXBits B x) = x := by
  apply decodeXBits_encodeXBits
  exact lt_trans hx (lt_two_pow_size B)

/-- Elementary arithmetic bound for the `(x, sign)` slot.  This proof is
    deliberately tactic-free so it cannot introduce classical choice into
    the executable label construction. -/
theorem factorCodeBound (B x : Nat) (sign : Bool) (hx : x < B) :
    2 * x + sign.toNat < 2 * B := by
  have hs : sign.toNat < 2 := by
    cases sign <;> decide
  have hx' : x + 1 ≤ B := Nat.succ_le_of_lt hx
  calc
    2 * x + sign.toNat < 2 * x + 2 :=
      Nat.add_lt_add_left hs (2 * x)
    _ = 2 * (x + 1) := by rw [Nat.mul_succ]
    _ ≤ 2 * B := Nat.mul_le_mul_left 2 hx'

/-- The deterministic numeric label `(x, sign)` in the fixed `2 * B` slot
    space.  `sign = 1` means the L109 high-y half-residue bit is set. -/
def factorCode (p B x y : Nat) (hx : x < B) : Fin (2 * B) :=
  let sign : Bool := decide ((p - 1) / 2 < y)
  ⟨2 * x + sign.toNat, factorCodeBound B x sign hx⟩

/-- Decode one already-separated L109 block: its x bits and its final sign
    bit.  No classical choice or finite enumeration is used. -/
def decodeFactorCode (B : Nat) (xBits : List Bool) (sign : Bool) :
    Option (Fin (2 * B)) :=
  let x := decodeXBits xBits
  if hx : x < B then
    some ⟨2 * x + sign.toNat, factorCodeBound B x sign hx⟩
  else
    none

/-- Exact block-level round trip: the decoded label is the direct
    `(x, sign)` code used by L109. -/
theorem decodeFactorCode_encode (p B x y : Nat) (hx : x < B) :
    decodeFactorCode B (encodeXBits B x) (decide ((p - 1) / 2 < y)) =
      some (factorCode p B x y hx) := by
  by_cases hs : (p - 1) / 2 < y
  · simp [decodeFactorCode, decodeXBits_encodeXBits_of_lt, hx, factorCode, hs]
  · simp [decodeFactorCode, decodeXBits_encodeXBits_of_lt, hx, factorCode, hs]

end ECDLPv2.L150

#print axioms ECDLPv2.L150.decodeBitsLE_bitsLE
#print axioms ECDLPv2.L150.decodeXBits_encodeXBits
#print axioms ECDLPv2.L150.lt_two_pow_size
#print axioms ECDLPv2.L150.decodeFactorCode_encode
