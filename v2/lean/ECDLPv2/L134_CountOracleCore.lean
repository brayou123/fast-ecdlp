import Mathlib

/-!
# L134: generic prefix-count self-reduction core

This file isolates the deterministic search step needed by the Semaev count oracle.
It does not modify L109 or any existing source file.

For a finite family of fixed-length bit strings, `prefixCount` counts the strings
extending a given proper prefix. If every proper-prefix count splits into the
counts of its two one-bit extensions, the greedy procedure constructs a full
member whenever the empty-prefix count is positive.
-/

namespace ECDLPv2.L134

/-- A string `s` extends `pref` when it is `pref` followed by a suffix. -/
def StartsWith (pref s : List Bool) : Prop :=
  ∃ suffix, s = pref ++ suffix

/-- Number of members of `S` that extend `pref`. -/
noncomputable def prefixCount (S : Finset (List Bool)) (pref : List Bool) : ℕ := by
  classical
  exact (S.filter (fun s => StartsWith pref s)).card

/-- If a full-length prefix has a positive extension count, it is a member. -/
theorem prefixCount_full_positive_mem
    (S : Finset (List Bool)) (L : ℕ)
    (hLen : ∀ s ∈ S, s.length = L)
    (pref : List Bool) (hPrefLen : pref.length = L)
    (hPos : 0 < prefixCount S pref) :
    pref ∈ S := by
  classical
  unfold prefixCount at hPos
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hPos
  rcases Finset.mem_filter.mp hs with ⟨hsS, hStarts⟩
  rcases hStarts with ⟨suffix, hEq⟩
  have hSuffixLen : suffix.length = 0 := by
    have hLengths : pref.length + suffix.length = pref.length := by
      calc
        pref.length + suffix.length = (pref ++ suffix).length := by simp
        _ = s.length := by rw [hEq]
        _ = L := hLen s hsS
        _ = pref.length := hPrefLen.symm
    omega
  have hSuffix : suffix = [] := by
    cases suffix with
    | nil => rfl
    | cons bit rest => simp at hSuffixLen
  subst suffix
  have hString : s = pref := by simpa using hEq
  rw [← hString]
  exact hsS

/-- Select the zero child when it is nonempty; otherwise select the one child. -/
def nextPrefix (C : List Bool → ℕ) (pref : List Bool) : List Bool :=
  pref ++ [if 0 < C (pref ++ [false]) then false else true]

/-- One step preserves positivity when the split identity holds at this prefix. -/
theorem nextPrefix_count_pos
    (C : List Bool → ℕ) (pref : List Bool)
    (hSplit :
      C pref = C (pref ++ [false]) + C (pref ++ [true]))
    (hPos : 0 < C pref) :
    0 < C (nextPrefix C pref) := by
  by_cases hZero : 0 < C (pref ++ [false])
  · simpa [nextPrefix, hZero] using hZero
  · have hOne : 0 < C (pref ++ [true]) := by omega
    simpa [nextPrefix, hZero] using hOne

/-- The prefix obtained after exactly `n` greedy bit choices. -/
def greedyPrefix (C : List Bool → ℕ) : ℕ → List Bool
  | 0 => []
  | n + 1 => nextPrefix C (greedyPrefix C n)

/-- Every greedy step appends exactly one bit. -/
theorem greedyPrefix_length (C : List Bool → ℕ) :
    ∀ n, (greedyPrefix C n).length = n := by
  intro n
  induction n with
  | zero => simp [greedyPrefix]
  | succ n ih => simp [greedyPrefix, nextPrefix, ih]

/--
The greedy procedure keeps a positive extension count through depth `L`.
The split identity is required only for proper prefixes (length < L); it is
not asserted at a completed string.
-/
theorem greedyPrefix_count_pos
    (C : List Bool → ℕ) (L : ℕ)
    (hSplit : ∀ pref, pref.length < L →
      C pref = C (pref ++ [false]) + C (pref ++ [true]))
    (hStart : 0 < C []) :
    ∀ n, n ≤ L → 0 < C (greedyPrefix C n) := by
  intro n hn
  induction n with
  | zero => simpa [greedyPrefix] using hStart
  | succ n ih =>
      have hPrefLen : (greedyPrefix C n).length = n :=
        greedyPrefix_length C n
      have hProper : (greedyPrefix C n).length < L := by omega
      exact nextPrefix_count_pos C (greedyPrefix C n)
        (hSplit (greedyPrefix C n) hProper) (ih (by omega))

/--
If `C` is the exact prefix count of a finite fixed-length family and its
binary split identity holds at every proper prefix, greedy decoding returns
an actual member of that family.
-/
theorem greedyPrefix_mem
    (S : Finset (List Bool)) (L : ℕ)
    (hLen : ∀ s ∈ S, s.length = L)
    (C : List Bool → ℕ)
    (hCount : ∀ pref, C pref = prefixCount S pref)
    (hSplit : ∀ pref, pref.length < L →
      C pref = C (pref ++ [false]) + C (pref ++ [true]))
    (hStart : 0 < C []) :
    greedyPrefix C L ∈ S := by
  have hPos : 0 < C (greedyPrefix C L) :=
    greedyPrefix_count_pos C L hSplit hStart L le_rfl
  have hPrefLen : (greedyPrefix C L).length = L :=
    greedyPrefix_length C L
  have hCountPos : 0 < prefixCount S (greedyPrefix C L) := by
    rw [← hCount (greedyPrefix C L)]
    exact hPos
  exact prefixCount_full_positive_mem S L hLen
    (greedyPrefix C L) hPrefLen hCountPos

end ECDLPv2.L134
