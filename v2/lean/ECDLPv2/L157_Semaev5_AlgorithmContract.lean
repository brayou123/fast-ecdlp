import ECDLPv2.L132_Final
import ECDLPv2.L147_SemaevPrefixCountBridge
import ECDLPv2.L155_PaddedFactorSlotOracle
import ECDLPv2.L119_WAlg
import ECDLPv2.L119_WMain
import ECDLPv2.L114_Main

/-!
# L157: Semaev-5 end-to-end algorithm contract

This module deliberately contains no `sorry` and no new axiom. It links the
verified components already present in the repository and makes the remaining
executable components explicit as data contracts. In particular, it does not
turn the noncomputable `L148.logicalOracle` into an executable oracle by fiat.

The target asymptotic is `p^(2/5+o(1))`: `f = 2*ceil(p^(1/5))` padded
factor slots; `O(f)` accepted relations; and `O(f^2 polylog p)` sparse solves
for the constant number of right-hand sides.
-/

namespace ECDLPv2.L157

/-- The actual five-factor counting theorem proved by the existing L132 engine. -/
theorem count5_has_subexponential_machine :
    type_of% (ECDLP109.countingRate 5) :=
  ECDLP.L132.countingRate_all 5

/-- The L109 count splits exactly into its two child prefixes. -/
theorem count5_prefix_split
    (x : ECDLP109.Inst) (pref : List Bool)
    (hDepth : pref.length < ECDLPv2.L147.stringLength 5 x) :
    ECDLP109.count 5 (ECDLPv2.L147.withPrefix x pref) =
      ECDLP109.count 5 (ECDLPv2.L147.withPrefix x (pref ++ [false])) +
      ECDLP109.count 5 (ECDLPv2.L147.withPrefix x (pref ++ [true])) :=
  ECDLPv2.L147.count_split 5 x pref hDepth

/-- A positive five-factor count has a valid five-point decomposition. -/
theorem count5_positive_has_padded_labels
    (p a b : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hp4 : p % 4 = 3)
    (hBpos : 0 < ECDLPv2.L148.boxBound p)
    (R : ECDLPv2.L155.CurvePoint p a b) (hR : R ≠ 0)
    (hCount : 0 < ECDLP109.count 5
      (ECDLPv2.L148.targetInst (p := p) a b R)) :
    ∃ t : Fin 5 → Fin (2 * ECDLPv2.L148.boxBound p),
      ∑ j, ECDLPv2.L155.paddedFactorBase p a b
        (ECDLPv2.L148.boxBound p) hchar hdisc (t j) = R :=
  ECDLPv2.L155.count_positive_to_padded_labels
    p a b hchar hdisc hp4 hBpos R hR hCount

/-- A concrete count callback for one L109 instance. Its `run` field is to be
realized by the Turing machine supplied by `count5_has_subexponential_machine`;
`correct` ties every query to the exact L109 count for that prefix. -/
structure FiveCountEngine where
  run : ECDLP109.Inst → Nat
  correct : ∀ x, run x = ECDLP109.count 5 x

/-- Executable deterministic unranking: at each bit, query the zero child and
choose it exactly when it has a positive extension count. -/
def prefixDecode (x : ECDLP109.Inst) (C : FiveCountEngine) : List Bool :=
  ECDLPv2.L134.greedyPrefix
    (fun pref => C.run (ECDLPv2.L147.withPrefix x pref))
    (ECDLPv2.L147.stringLength 5 x)

/-- If the initial count is positive, the unranked bits are an actual complete
L109 decomposition string. This is a direct composition of L147's split proof
with the supplied count engine; no `Classical.choose` is used. -/
theorem prefixDecode_sound
    (x : ECDLP109.Inst) (C : FiveCountEngine)
    (hStart : 0 < C.run (ECDLPv2.L147.withPrefix x [])) :
    prefixDecode x C ∈ ECDLPv2.L147.fullFinset 5 x := by
  apply ECDLPv2.L134.greedyPrefix_mem
    (ECDLPv2.L147.fullFinset 5 x) (ECDLPv2.L147.stringLength 5 x)
  · intro s hs
    exact ECDLPv2.L147.fullStrings_length 5 x
      ((ECDLPv2.L147.mem_fullFinset 5 x s).mp hs)
  · intro pref
    calc
      C.run (ECDLPv2.L147.withPrefix x pref) =
          ECDLP109.count 5 (ECDLPv2.L147.withPrefix x pref) :=
        C.correct (ECDLPv2.L147.withPrefix x pref)
      _ = ECDLPv2.L134.prefixCount (ECDLPv2.L147.fullFinset 5 x) pref :=
        (ECDLPv2.L147.prefixCount_eq_count 5 x pref).symm
  · intro pref hDepth
    rw [C.correct (ECDLPv2.L147.withPrefix x pref),
        C.correct (ECDLPv2.L147.withPrefix x (pref ++ [false])),
        C.correct (ECDLPv2.L147.withPrefix x (pref ++ [true]))]
    exact ECDLPv2.L147.count_split 5 x pref hDepth
  · exact hStart

/-- Parse one fixed-width `(x,sign)` block. The `x` part is exactly
`Nat.size B` bits in the L109 big-endian convention; the final bit is high-y. -/
def decodeSignedBlock (B : Nat) (block : List Bool) : Option (Fin (2 * B)) :=
  match block.take (Nat.size B), block.drop (Nat.size B) with
  | xBits, [sign] => ECDLPv2.L150.decodeFactorCode B xBits sign
  | _, _ => none

/-- Parse the five concatenated L109 blocks into direct signed factor slots.
This operation is executable and uses no enumeration of affine points. -/
def decodeFiveLabels (B : Nat) (bits : List Bool) :
    Option (Fin 5 → Fin (2 * B)) := by
  let w := Nat.size B + 1
  if hLen : bits.length = 5 * w then
    let at : Fin 5 → Option (Fin (2 * B)) := fun i =>
      decodeSignedBlock B ((bits.drop (i.val * w)).take w)
    if hAt : ∀ i, (at i).isSome = true then
      exact some (fun i => ECDLPv2.L153.getSome (at i) (hAt i))
    else
      exact none
  else
    exact none

/-- The slot answer together with certificates that all five slots are valid
curve points and that their sum is the requested target. -/
abbrev CertifiedFiveAnswer
    (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (R : ECDLPv2.L155.CurvePoint p a b) :=
  { t : Fin 5 → Fin (2 * B) //
    (∀ i, (ECDLPv2.L152.decodeSlot p a b B (t i)).isSome = true) ∧
      (∑ i, ECDLPv2.L155.paddedFactorBase p a b B hchar hdisc (t i)) = R }

/-- Build a certified Semaev-5 answer from the unranked bit string. Invalid
blocks, invalid signed roots, or a failed point-sum check are rejected. -/
def answerFromPrefix
    (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (R : ECDLPv2.L155.CurvePoint p a b) (bits : List Bool) :
    Option (CertifiedFiveAnswer p a b B hchar hdisc R) := by
  cases hDecode : decodeFiveLabels B bits with
  | none => exact none
  | some t =>
      haveI : Decidable (∀ i, (ECDLPv2.L152.decodeSlot p a b B (t i)).isSome = true) := inferInstance
      by_cases hValid : ∀ i, (ECDLPv2.L152.decodeSlot p a b B (t i)).isSome = true
      · haveI : Decidable
            ((∑ i, ECDLPv2.L155.paddedFactorBase p a b B hchar hdisc (t i)) = R) := inferInstance
        by_cases hSum :
            (∑ i, ECDLPv2.L155.paddedFactorBase p a b B hchar hdisc (t i)) = R
        · exact some ⟨t, hValid, hSum⟩
        · exact none
      · exact none

/-- Forget the certificate only after constructing it. -/
def answerFromPrefixLabels
    (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (R : ECDLPv2.L155.CurvePoint p a b) (bits : List Bool) :
    Option (Fin 5 → Fin (2 * B)) :=
  (answerFromPrefix p a b B hchar hdisc R bits).map Subtype.val

/-- Soundness of the executable prefix-decoding answer: every accepted answer
really sums to the requested curve point. -/
theorem answerFromPrefixLabels_sound
    (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (R : ECDLPv2.L155.CurvePoint p a b) (bits : List Bool)
    (t : Fin 5 → Fin (2 * B))
    (hAnswer : answerFromPrefixLabels p a b B hchar hdisc R bits = some t) :
    (∑ i, ECDLPv2.L155.paddedFactorBase p a b B hchar hdisc (t i)) = R := by
  unfold answerFromPrefixLabels at hAnswer
  cases hCert : answerFromPrefix p a b B hchar hdisc R bits with
  | none => simp [hCert] at hAnswer
  | some cert =>
      have hEq : cert.val = t := Option.some.inj (by simpa [hCert] using hAnswer)
      rw [← hEq]
      exact cert.property.2

/-- Five-point factor-base oracle contract. `answer` is intended to be
`answerFromPrefixLabels` with the prefix produced by `prefixDecode`. `sound` is
the exact row correctness condition consumed by the L119 planted collector. -/
structure FivePointOracle (G : Type*) [AddCommGroup G] (f : Nat) where
  FB : Fin f → G
  answer : G → Option (Fin 5 → Fin f)
  defaultTuple : Fin 5 → Fin f
  sound : ∀ (R : G) (t : Fin 5 → Fin f),
    answer R = some t → (∑ j, FB (t j)) = R

/-- The count-driven answer for one target on the chosen short Weierstrass
model. The bit parser and root decoder are executable; the final validity and
sum checks turn malformed outputs into `none`. -/
def curveFiveOracleAnswer
    (p a b : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (C : FiveCountEngine)
    (R : ECDLPv2.L155.CurvePoint p a b) :
    Option (Fin 5 → Fin (2 * ECDLPv2.L148.boxBound p)) :=
  answerFromPrefixLabels p a b (ECDLPv2.L148.boxBound p) hchar hdisc R
    (prefixDecode (ECDLPv2.L148.targetInst (p := p) a b R) C)

/-- Parser-completeness contract. It is the precise remaining bit-level proof:
any genuine L109 five-point string must split into five blocks, each block must
round-trip through L150, and the resulting slots must be the five certified
factor-base points with the requested sum. -/
structure PrefixParserContract
    (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hB : B = ECDLPv2.L148.boxBound p) where
  complete : ∀ (R : ECDLPv2.L155.CurvePoint p a b) (bits : List Bool),
    bits ∈ ECDLP109.strings 5 (ECDLPv2.L148.targetInst (p := p) a b R) →
    ∃ t : Fin 5 → Fin (2 * B),
      decodeFiveLabels B bits = some t ∧
      (∀ i, (ECDLPv2.L152.decodeSlot p a b B (t i)).isSome = true) ∧
      (∑ i, ECDLPv2.L155.paddedFactorBase p a b B hchar hdisc (t i)) = R

/-- A parser-completeness proof makes the certified answer nonempty for every
full L109 decomposition string. -/
theorem answerFromPrefixLabels_complete
    (p a b B : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hB : B = ECDLPv2.L148.boxBound p)
    (Parser : PrefixParserContract p a b B hchar hdisc hB)
    (R : ECDLPv2.L155.CurvePoint p a b) (bits : List Bool)
    (hBits : bits ∈ ECDLP109.strings 5
      (ECDLPv2.L148.targetInst (p := p) a b R)) :
    (answerFromPrefixLabels p a b B hchar hdisc R bits).isSome = true := by
  obtain ⟨t, hDecode, hValid, hSum⟩ := Parser.complete R bits hBits
  simp [answerFromPrefixLabels, answerFromPrefix, hDecode, hValid, hSum]

/-- Soundness of the count-driven oracle: every nonempty answer is checked
against the actual group law before it is accepted by the relation collector. -/
theorem curveFiveOracleAnswer_sound
    (p a b : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (C : FiveCountEngine)
    (R : ECDLPv2.L155.CurvePoint p a b)
    (t : Fin 5 → Fin (2 * ECDLPv2.L148.boxBound p))
    (hAnswer : curveFiveOracleAnswer p a b hchar hdisc C R = some t) :
    (∑ i, ECDLPv2.L155.paddedFactorBase p a b
      (ECDLPv2.L148.boxBound p) hchar hdisc (t i)) = R := by
  exact answerFromPrefixLabels_sound p a b (ECDLPv2.L148.boxBound p)
    hchar hdisc R (prefixDecode (ECDLPv2.L148.targetInst (p := p) a b R) C)
    t hAnswer

/-- Completeness of the count-driven answer, conditional only on the explicit
five-block parser round-trip contract. A positive count is greedily unranked to
a full string by L147, then parsed and checked by `answerFromPrefixLabels`. -/
theorem curveFiveOracleAnswer_complete
    (p a b : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (C : FiveCountEngine)
    (Parser : PrefixParserContract p a b (ECDLPv2.L148.boxBound p)
      hchar hdisc rfl)
    (R : ECDLPv2.L155.CurvePoint p a b) (hR : R ≠ 0)
    (hCount : 0 < ECDLP109.count 5
      (ECDLPv2.L148.targetInst (p := p) a b R)) :
    (curveFiveOracleAnswer p a b hchar hdisc C R).isSome = true := by
  let x := ECDLPv2.L148.targetInst (p := p) a b R
  have hStart : 0 < C.run (ECDLPv2.L147.withPrefix x []) := by
    rw [C.correct (ECDLPv2.L147.withPrefix x [])]
    simpa [x, ECDLPv2.L148.targetInst, ECDLPv2.L147.withPrefix] using hCount
  have hMember : prefixDecode x C ∈ ECDLPv2.L147.fullFinset 5 x :=
    prefixDecode_sound x C hStart
  have hBits : prefixDecode x C ∈ ECDLP109.strings 5
      (ECDLPv2.L148.targetInst (p := p) a b R) := by
    have hFull := (ECDLPv2.L147.mem_fullFinset 5 x (prefixDecode x C)).mp hMember
    simpa [x, ECDLPv2.L147.fullStrings, ECDLPv2.L147.withPrefix,
      ECDLPv2.L148.targetInst] using hFull
  have hSome := answerFromPrefixLabels_complete p a b
    (ECDLPv2.L148.boxBound p) hchar hdisc rfl Parser R
    (prefixDecode x C) hBits
  simpa [curveFiveOracleAnswer, x] using hSome

/-- Instantiate the Semaev-5 factor-base oracle directly from the count engine.
The only remaining count-side work is to realize `FiveCountEngine.run` by the
machine whose existence is supplied by `count5_has_subexponential_machine`. -/
def curveFiveOracle
    (p a b : Nat) [Fact p.Prime]
    (hchar : ringChar (ZMod p) ≠ 2)
    (hdisc : ECDLP.L43.disc (a : ZMod p) (b : ZMod p) ≠ 0)
    (hBpos : 0 < ECDLPv2.L148.boxBound p)
    (C : FiveCountEngine) :
    FivePointOracle (ECDLPv2.L155.CurvePoint p a b)
      (2 * ECDLPv2.L148.boxBound p) where
  FB := ECDLPv2.L155.paddedFactorBase p a b
    (ECDLPv2.L148.boxBound p) hchar hdisc
  answer := curveFiveOracleAnswer p a b hchar hdisc C
  defaultTuple := fun _ => ⟨0, by omega⟩
  sound := by
    intro R t hAnswer
    exact curveFiveOracleAnswer_sound p a b hchar hdisc C R t hAnswer

/-- Instantiate the actual L119 planted-row collector from a sound Semaev-5
oracle. The output is the repository's `RoundSpecW`, not a paper-only sketch. -/
noncomputable def plantedRound
    {G : Type*} [AddCommGroup G]
    {N f s Nd : Nat} [NeZero N] [NeZero Nd]
    (V : Fin 4 → G) (hN : ∀ g : G, N • g = 0)
    (O : FivePointOracle G f) :
    ECDLP.L119.RoundSpecW V hN f s Nd (Option (Fin 5 → Fin f)) :=
  ECDLP.L119.algSpec V hN O.FB
    (fun (_ : List (Option (Fin 5 → Fin f))) (R : G) => O.answer R)
    id O.defaultTuple
    (by
      intro _ R t hAnswer
      exact O.sound R t hAnswer)

/-- The row identities used by the relation lattice are proved by the concrete
L119 collector once the oracle's answer-soundness contract is met. -/
theorem plantedRound_rows_are_true
    {G : Type*} [AddCommGroup G]
    {N f s Nd : Nat} [NeZero N] [NeZero Nd]
    (V : Fin 4 → G) (hN : ∀ g : G, N • g = 0)
    (O : FivePointOracle G f) :
    ∀ (ν : Int) (a : Fin Nd → (Fin 4 → ZMod N)),
      (plantedRound V hN O).Acc
        (ECDLP.L114.trans (ECDLP.L114.evG V hN)
          (fun (_ : List (Option (Fin 5 → Fin f))) (R : G) => O.answer R)
          ((plantedRound V hN O).shift ν) [] Nd a) →
      ∀ i,
        ∑ F, ECDLP.L114.relMat
          ((plantedRound V hN O).Ttop
            (ECDLP.L114.trans (ECDLP.L114.evG V hN)
              (fun (_ : List (Option (Fin 5 → Fin f))) (R : G) => O.answer R)
              ((plantedRound V hN O).shift ν) [] Nd a))
          ((plantedRound V hN O).Rint
            (ECDLP.L114.trans (ECDLP.L114.evG V hN)
              (fun (_ : List (Option (Fin 5 → Fin f))) (R : G) => O.answer R)
              ((plantedRound V hN O).shift ν) [] Nd a)) ν i F • O.FB F =
          ECDLP.L114.evG V hN
            (a ((plantedRound V hN O).pos
              (ECDLP.L114.trans (ECDLP.L114.evG V hN)
                (fun (_ : List (Option (Fin 5 → Fin f))) (R : G) => O.answer R)
                ((plantedRound V hN O).shift ν) [] Nd a) i)) := by
  exact ECDLP.L119.algSpec_row_rel V hN O.FB
    (fun (_ : List (Option (Fin 5 → Fin f))) (R : G) => O.answer R)
    id O.defaultTuple (by
      intro _ R t hAnswer
      exact O.sound R t hAnswer)


/-- Forget the generic-arity wrapper while keeping the same four tag generators.
This connects the concrete L119 collector to the fixed-four-generator L114
recovery theorem. -/
def toFixedRoundSpec
    {G : Type*} [AddCommGroup G]
    {N f s Nd : Nat} [NeZero N] {O : Type*}
    (H1 H2 P Q : G) (hN : ∀ g : G, N • g = 0)
    (R : ECDLP.L119.RoundSpecW ![H1, H2, P, Q] hN f s Nd O) :
    ECDLP.L114.RoundSpec ![H1, H2, P, Q] hN f s Nd O :=
  { FB := R.FB
    Orc := R.Orc
    shift := R.shift
    Acc := R.Acc
    pos := R.pos
    Ttop := R.Ttop
    Rint := R.Rint
    pos_inj := R.pos_inj
    row_rel := R.row_rel }

/-- The `GoodAtW` lattice-generation condition becomes exactly the `GoodAt`
condition required by the old L114 recovery theorem after forgetting only the
RoundSpec wrapper. -/
theorem goodAtW_to_goodAt
    {G : Type*} [AddCommGroup G]
    {N f s Nd : Nat} [NeZero N] {O : Type*}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H1 H2 P Q : G) (hN : ∀ g : G, N • g = 0)
    (R : ECDLP.L119.RoundSpecW ![H1, H2, P, Q] hN f s Nd O)
    (q : ι → Nat) (i : ι) (hq : q i * ECDLP.L114.cofac q i = N)
    (ν : Int) (a : Fin Nd → (Fin 4 → ZMod N))
    (hGood : ECDLP.L119.GoodAtW ![H1, H2, P, Q] hN R q i hq ν a) :
    ECDLP.L114.GoodAt H1 H2 P Q hN (toFixedRoundSpec H1 H2 P Q hN R)
      q i hq ν a := by
  simpa [ECDLP.L119.GoodAtW, ECDLP.L114.GoodAt, toFixedRoundSpec] using hGood

/-- The actual fixed-four-generator round used by L114 recovery, built from
L119's concrete five-point planted collector. -/
noncomputable def fixedPlantedRound
    {G : Type*} [AddCommGroup G]
    {N f s Nd : Nat} [NeZero N] [NeZero Nd]
    (H1 H2 P Q : G) (hN : ∀ g : G, N • g = 0)
    (O : FivePointOracle G f) :
    ECDLP.L114.RoundSpec ![H1, H2, P, Q] hN f s Nd
      (Option (Fin 5 → Fin f)) :=
  toFixedRoundSpec H1 H2 P Q hN (plantedRound ![H1, H2, P, Q] hN O)

/-- A row-sparse matrix has at most six nonzero entries per row: at most
five factor-base multiplicities and the planted diagonal correction. -/
def SixSparse {q f : Nat} [Fact q.Prime]
    (A : Matrix (Fin f) (Fin f) (ZMod q)) : Prop :=
  ∀ i, (Finset.univ.filter (fun j => A i j ≠ 0)).card ≤ 6

/-- The linear-algebra boundary is explicit. `solve` computes the five sparse
systems `Aᵀ X = Rᵀ`; correctness is checked in the prime field. The cost field
is where the Wiedemann proof must establish quadratic dependence on f for
six-sparse matrices. This is a contract, not an implementation claim. -/
structure SparseSolveContract (q f s : Nat) [Fact q.Prime] where
  solve : Matrix (Fin f) (Fin f) (ZMod q) →
    Matrix (Fin s) (Fin f) (ZMod q) →
    Option (Matrix (Fin f) (Fin s) (ZMod q))
  solve_correct : ∀ (A : Matrix (Fin f) (Fin f) (ZMod q))
      (R : Matrix (Fin s) (Fin f) (ZMod q)) (X : Matrix (Fin f) (Fin s) (ZMod q)),
      solve A R = some X → A.transpose * X = R.transpose
  work : Matrix (Fin f) (Fin f) (ZMod q) →
    Matrix (Fin s) (Fin f) (ZMod q) → Nat
  quadratic_bound : ∃ C : Nat, ∀ A R, SixSparse A →
    work A R ≤ C * (s + 1) * (f + 1) ^ 2 * (Nat.size q + 1) ^ 2

/-- Howell is also represented by an executable contract. `HowellSpec` is the
same specification consumed by L114's already-proved correctness theorem. -/
structure HowellEngine (q s : Nat) [NeZero q] where
  run : (Fin s → Fin 4 → ZMod q) → Option Int
  correct : ∀ μ, ECDLP.L114.HowellSpec μ (run μ)
  work : (Fin s → Fin 4 → ZMod q) → Nat
  polylog_bound : ∃ C d : Nat, ∀ μ,
    work μ ≤ C * (s + 1) ^ d * (Nat.size q + 1) ^ d

/-- Final stage of the algorithm: if every large-prime relation lattice is
correctly generated and Howell/PH outputs satisfy their machine contracts,
L114 proves the returned CRT value is the required discrete logarithm. -/
theorem final_stage_correct
    {G : Type*} [AddCommGroup G]
    {N f s Nd : Nat} [NeZero N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H1 H2 P Q : G) (hN : ∀ g : G, N • g = 0)
    (R : ECDLP.L114.RoundSpec ![H1, H2, P, Q] hN f s Nd
      (Option (Fin 5 → Fin f)))
    (q : ι → Nat) (hq0 : ∀ i, q i ≠ 0)
    (hpair : Pairwise (Function.onFun Nat.Coprime q))
    (hNprod : N = ∏ j, q j)
    (hqM : ∀ i, q i * ECDLP.L114.cofac q i = N)
    (d : Int) (hQ : Q = d • P) (ν : Int)
    (a : Fin Nd → (Fin 4 → ZMod N)) (I : Finset ι)
    (hGood : ∀ i ∈ I,
      ECDLP.L114.GoodAt H1 H2 P Q hN R q i (hqM i) ν a)
    (res : ι → Option Int)
    (hHow : ∀ i ∈ I,
      ECDLP.L114.HowellSpec
        (ECDLP.L114.combHom (ECDLP.L114.rho (Dvd.intro _ (hqM i)))
          (ECDLP.L114.kerMat (q i)
            (R.Ttop (ECDLP.L114.trans
              (ECDLP.L114.evG ![H1, H2, P, Q] hN) R.Orc (R.shift ν) [] Nd a))
            (R.Rint (ECDLP.L114.trans
              (ECDLP.L114.evG ![H1, H2, P, Q] hN) R.Orc (R.shift ν) [] Nd a)) ν)
          (fun r => a (R.pos (ECDLP.L114.trans
            (ECDLP.L114.evG ![H1, H2, P, Q] hN) R.Orc (R.shift ν) [] Nd a) r)))
        (res i))
    (hPH : ∀ i, i ∉ I → ∃ z : Int,
      res i = some z ∧
        (addOrderOf (ECDLP.L114.cofac q i • P) : Int) ∣ z - d) :
    ∃ out, ECDLP.L114.runFinal q P Q res = some out ∧ out • P = Q :=
  ECDLP.L114.round_output H1 H2 P Q hN R q hq0 hpair hNprod hqM
    d hQ ν a I hGood res hHow hPH

/-- Runtime target that the complete implementation must establish. The
polynomial factor allows logarithmic overhead in the input length. -/
def CandidateRuntimeBound (runtime : Nat → Nat) : Prop :=
  ∃ C : Nat, ∀ L,
    runtime L ≤ C * 2 ^ ((2 * L) / 5) * (L + 1) ^ 10

/-- The target exponent 2/5 is strictly below the square-root exponent 1/2.
This arithmetic fact alone does NOT prove CandidateRuntimeBound. -/
theorem two_fifths_below_one_half :
    (2 : ℚ) / 5 < (1 : ℚ) / 2 := by norm_num

#print axioms count5_has_subexponential_machine
#print axioms count5_prefix_split
#print axioms count5_positive_has_padded_labels
#print axioms answerFromPrefixLabels_complete
#print axioms curveFiveOracleAnswer_sound
#print axioms curveFiveOracleAnswer_complete
#print axioms plantedRound_rows_are_true
#print axioms goodAtW_to_goodAt
#print axioms fixedPlantedRound
#print axioms final_stage_correct
#print axioms two_fifths_below_one_half

end ECDLPv2.L157
