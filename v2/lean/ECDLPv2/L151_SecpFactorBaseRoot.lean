import ECDLPv2.L150_CodedFactorBaseOracle

/-!
# L151: verified modular square-root decoding for the secp256k1 prime shape.

For a prime `p` with `p % 4 = 3`, a square `z = y^2` has a deterministic root candidate
`z ^ ((p + 1) / 4)`.  We verify the candidate by squaring before returning it,
then choose between it and its negation using exactly L109's high-half bit
`(p - 1) / 2 < y.val`.  The decoder returns a subtype carrying both checks.

This module deliberately stops at field coordinates.  It does not yet claim
the affine-point table, the five-block parser, or the L119 oracle bridge.
-/

namespace ECDLPv2.L151

/-- The deterministic square-root candidate for primes congruent to `3 mod 4`. -/
def rootCandidate (p : Nat) [CommRing (ZMod p)] (z : ZMod p) : ZMod p :=
  z ^ ((p + 1) / 4)

/-- If `z` is a square, the exponent `(p+1)/4` produces a square root. -/
theorem rootCandidate_sq_of_square (p : Nat) [CommRing (ZMod p)] [Fact p.Prime]
    (hp4 : p % 4 = 3) {z y : ZMod p} (hy : y ^ 2 = z) :
    (rootCandidate p z) ^ 2 = z := by
  by_cases hy0 : y = 0
  · subst y
    have hz : z = 0 := by simpa using hy.symm
    subst z
    have hexp : (p + 1) / 4 ≠ 0 := by omega
    simp [rootCandidate, hexp]
  · have hFermat : y ^ (p - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one hy0
    have hE1 : ((p + 1) / 4) * 2 = (p + 1) / 2 := by omega
    have hE2 : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
    have hE3 : 2 * ((p - 1) / 2) = p - 1 := by omega
    calc
      (rootCandidate p z) ^ 2 = z ^ (((p + 1) / 4) * 2) := by
        simp only [rootCandidate]
        rw [← pow_mul]
      _ = z ^ ((p + 1) / 2) := by rw [hE1]
      _ = z ^ ((p - 1) / 2 + 1) := by rw [hE2]
      _ = z ^ ((p - 1) / 2) * z := by rw [pow_succ]
      _ = (y ^ 2) ^ ((p - 1) / 2) * z :=
        congrArg (fun t : ZMod p => t ^ ((p - 1) / 2) * z) hy.symm
      _ = y ^ (2 * ((p - 1) / 2)) * z := by rw [← pow_mul]
      _ = y ^ (p - 1) * z := by rw [hE3]
      _ = z := by rw [hFermat]; simp

/-- The exact sign convention used in `ECDLP109.encodeDecomposition`. -/
def highYBit (p : Nat) (y : ZMod p) : Bool :=
  decide ((p - 1) / 2 < y.val)

/-- Negation swaps the lower and upper halves for every nonzero residue. -/
theorem highYBit_neg (p : Nat) [Fact p.Prime]
    (hp4 : p % 4 = 3) {y : ZMod p} (hy : y ≠ 0) :
    highYBit p (-y) = !(highYBit p y) := by
  have hpOdd : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hypos : 0 < y.val := ZMod.val_pos.mpr hy
  have hylt : y.val < p := ZMod.val_lt y
  unfold highYBit
  rw [ZMod.neg_val]
  simp only [if_neg hy]
  by_cases h : (p - 1) / 2 < y.val
  · have h' : ¬ ((p - 1) / 2 < p - y.val) := by omega
    simp [h, h']
  · have h' : (p - 1) / 2 < p - y.val := by omega
    simp [h, h']

/-- Select the one of `r` and `-r` whose high-half bit matches `sign`. -/
def selectRoot (p : Nat) (r : ZMod p) (sign : Bool) : ZMod p :=
  if highYBit p r == sign then r else -r

/-- Negating a verified root preserves its square. -/
theorem selectRoot_sq {p : Nat} {r z : ZMod p} {sign : Bool}
    (hr : r ^ 2 = z) : (selectRoot p r sign) ^ 2 = z := by
  unfold selectRoot
  split_ifs <;> simp [hr]

/-- If `y` is a root with the requested L109 sign, the selector recovers `y`.
    This includes the special root `y = 0`, whose only canonical sign is `false`. -/
theorem selectRoot_eq_of_square_root (p : Nat) [CommRing (ZMod p)] [Fact p.Prime]
    (hp4 : p % 4 = 3) {z y : ZMod p} (sign : Bool)
    (hy2 : y ^ 2 = z) (hbit : highYBit p y = sign) :
    selectRoot p (rootCandidate p z) sign = y := by
  have hr : (rootCandidate p z) ^ 2 = z :=
    rootCandidate_sq_of_square p hp4 hy2
  have hfac : (rootCandidate p z - y) * (rootCandidate p z + y) = 0 := by
    calc
      (rootCandidate p z - y) * (rootCandidate p z + y) =
          (rootCandidate p z) ^ 2 - y ^ 2 := by ring
      _ = z - z := by rw [hr, hy2]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with hleft | hright
  · have heq : rootCandidate p z = y := sub_eq_zero.mp hleft
    simp [selectRoot, heq, hbit]
  · have heq : rootCandidate p z = -y :=
      eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hright)
    by_cases hy0 : y = 0
    · have heq0 : rootCandidate p z = 0 := by simpa [hy0] using heq
      have hsign : sign = false := by
        have hzero : highYBit p (0 : ZMod p) = false := by simp [highYBit]
        rw [hy0, hzero] at hbit
        exact hbit.symm
      subst sign
      simp [selectRoot, heq0, hy0, highYBit]
    · have hneg : highYBit p (-y) = !highYBit p y := highYBit_neg p hp4 hy0
      have hc : highYBit p (rootCandidate p z) = !sign := by
        rw [heq, hneg, hbit]
      have hminus : -(rootCandidate p z) = y := by
        rw [heq]
        simp
      cases sign <;> simp [selectRoot, hc, hminus]

/-- A root decoder whose successful result carries machine-checkable equation
    and sign evidence.  The `none` branch rejects nonresidues and impossible
    sign encodings (notably `sign = true` when the only root is zero). -/
def decodeRoot (p : Nat) [CommRing (ZMod p)] (z : ZMod p) (sign : Bool) :
    Option {y : ZMod p // y ^ 2 = z ∧ highYBit p y = sign} :=
  let r := rootCandidate p z
  if hr : r ^ 2 = z then
    let y := selectRoot p r sign
    if hs : highYBit p y = sign then
      some ⟨y, selectRoot_sq hr, hs⟩
    else
      none
  else
    none

/-- Completeness: for `p = 3 mod 4`, every actual square root with its L109
    sign bit is recovered exactly by `decodeRoot`. -/
theorem decodeRoot_complete (p : Nat) [CommRing (ZMod p)] [Fact p.Prime]
    (hp4 : p % 4 = 3) {z y : ZMod p} (sign : Bool)
    (hy2 : y ^ 2 = z) (hbit : highYBit p y = sign) :
    decodeRoot p z sign = some ⟨y, hy2, hbit⟩ := by
  have hr : (rootCandidate p z) ^ 2 = z :=
    rootCandidate_sq_of_square p hp4 hy2
  have hsel : selectRoot p (rootCandidate p z) sign = y :=
    selectRoot_eq_of_square_root p hp4 sign hy2 hbit
  simp [decodeRoot, hr, hsel, hbit]

end ECDLPv2.L151
