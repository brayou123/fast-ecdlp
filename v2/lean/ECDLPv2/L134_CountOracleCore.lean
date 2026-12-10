import Mathlib

/-!
# L134: generic prefix-count self-reduction core

This file isolates the deterministic search step needed by the Semaev count oracle.
It does not modify L109 or any existing source file.

For a finite family of fixed-length bit strings, `prefixCount` counts the strings
extending a given prefix. If every prefix count splits into its two one-bit
extensions, the greedy procedure below constructs a full member whenever the
empty-prefix count is positive.
-/

namespace ECDLPv2.L134

/-- A string `s` extends `prefix` when it is `prefix` followed by a suffix. -/
def StartsWith (prefix s : List Bool) : Prop :=
  ∃ suffix, s = prefix ++ suffix

/-- Number of members of `S` that extend `prefix`. -/
noncomputable def prefixCount (S : Finset (List Bool)) (prefix : List Bool) : ℕ := by
  classical
  exact (S.filter (fun s => StartsWith prefix s)).card

/-- If a prefix has full target length, a positive extension count means it is a member. -/
theorem prefixCount_full_positive_mem
    (S : Finset (List Bool)) (L : ℕ)
    (hLen : ∀ s ∈ S, s.length = L)
    (prefix : List Bool) (hPrefixLen : prefix.length = L)
    (hPos : 0 < prefixCount S prefix) :
    prefix ∈ S := by
  classical
  unfold prefixCount at hPos
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hPos
  rcases Finset.mem_filter.mp hs with ⟨hsS, hStarts⟩
  rcases hStarts with ⟨suffix, hEq⟩
  have hSuffixLen : suffix.length = 0 := by
    have hLengths : prefix.length + suffix.length = prefix.length := by
      calc
        prefix.length + suffix.length = (prefix ++ suffix).length := by simp
        _ = s.length := by rw [hEq]
        _ = L := hLen s hsS
        _ = prefix.length := hPrefixLen.symm
    omega
  have hSuffix : suffix = [] := by
    cases suffix with
    | nil => rfl
    | cons bit rest => simp at hSuffixLen
  subst suffix
  have hString : s = prefix := by simpa using hEq
  rw [← hString]
  exact hsS

/-- Select the zero child when it is nonempty; otherwise select the one child. -/
def nextPrefix (C : List Bool → ℕ) (prefix : List Bool) : List Bool :=
  prefix ++ [if 0 < C (prefix ++ [false]) then false else true]

/-- One step preserves positivity, provided prefix counts split exactly. -/
theorem nextPrefix_count_pos
    (C : List Bool → ℕ)
    (hSplit : ∀ prefix,
      C prefix = C (prefix ++ [false]) + C (prefix ++ [true]))
    (prefix : List Bool) (hPos : 0 < C prefix) :
    0 < C (nextPrefix C prefix) := by
  by_cases hZero : 0 < C (prefix ++ [false])
  · simpa [nextPrefix, hZero] using hZero
  · have hOne : 0 < C (prefix ++ [true]) := by
      have h := hSplit prefix
      omega
    simpa [nextPrefix, hZero] using hOne

/-- The prefix obtained after exactly `n` greedy bit choices. -/
def greedyPrefix (C : List Bool → ℕ) : ℕ → List Bool
  | 0 => []
  | n + 1 => nextPrefix C (greedyPrefix C n)

/-- The greedy procedure keeps a positive extension count at every depth. -/
theorem greedyPrefix_count_pos
    (C : List Bool → ℕ)
    (hSplit : ∀ prefix,
      C prefix = C (prefix ++ [false]) + C (prefix ++ [true]))
    (hStart : 0 < C []) :
    ∀ n, 0 < C (greedyPrefix C n) := by
  intro n
  induction n with
  | zero => simpa [greedyPrefix] using hStart
  | succ n ih =>
      simpa [greedyPrefix] using nextPrefix_count_pos C hSplit (greedyPrefix C n) ih

/-- Every greedy step appends exactly one bit. -/
theorem greedyPrefix_length (C : List Bool → ℕ) :
    ∀ n, (greedyPrefix C n).length = n := by
  intro n
  induction n with
  | zero => simp [greedyPrefix]
  | succ n ih => simp [greedyPrefix, nextPrefix, ih]

/--
If `C` is the exact prefix count of a finite fixed-length family and satisfies
binary splitting, the greedy decoder returns an actual member of that family.
-/
theorem greedyPrefix_mem
    (S : Finset (List Bool)) (L : ℕ)
    (hLen : ∀ s ∈ S, s.length = L)
    (C : List Bool → ℕ)
    (hCount : ∀ prefix, C prefix = prefixCount S prefix)
    (hSplit : ∀ prefix,
      C prefix = C (prefix ++ [false]) + C (prefix ++ [true]))
    (hStart : 0 < C []) :
    greedyPrefix C L ∈ S := by
  have hPos : 0 < C (greedyPrefix C L) :=
    greedyPrefix_count_pos C hSplit hStart L
  have hPrefixLen : (greedyPrefix C L).length = L := greedyPrefix_length C L
  have hCountPos : 0 < prefixCount S (greedyPrefix C L) := by
    rw [← hCount (greedyPrefix C L)]
    exact hPos
  exact prefixCount_full_positive_mem S L hLen (greedyPrefix C L) hPrefixLen hCountPos

end ECDLPv2.L134
