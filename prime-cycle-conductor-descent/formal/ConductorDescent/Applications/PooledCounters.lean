module

public import ConductorDescent.Applications.PooledReading

/-!
# Reading the three multiplicity thresholds

The running masks record lower bounds one, two and three for the
length of the list of active edges. The arguments need only lower
bounds, so no assumption on duplicates in an input list is needed.
-/

public section

namespace ConductorDescent.Pooled

open Packed renaming Triple → Edge

/-- The edges retained in a particular allocation. -/
@[expose]
def retained (x : List ℕ) (t : ℕ) (L : List Edge) : List Edge :=
  L.filter fun e => (active x e).testBit t

theorem thresholds (x : List ℕ) (t : ℕ) (L : List Edge) :
    ((counts x L).1.testBit t = true ↔ 1 ≤ (retained x t L).length) ∧
    ((counts x L).2.1.testBit t = true ↔ 2 ≤ (retained x t L).length) ∧
    ((counts x L).2.2.testBit t = true ↔ 3 ≤ (retained x t L).length) := by
  unfold retained
  induction L with
  | nil => simp [counts]
  | cons e L ih =>
    simp only [counts, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
      ih.1, ih.2.1, ih.2.2, List.filter_cons]
    by_cases he : (active x e).testBit t = true
    · simp only [he, ite_true, List.length_cons, true_and, or_true, true_iff]
      omega
    simp [he]

end ConductorDescent.Pooled
