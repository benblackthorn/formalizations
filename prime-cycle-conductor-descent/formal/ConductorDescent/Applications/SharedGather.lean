module

public import ConductorDescent.Applications.SharedStack
public import ConductorDescent.Applications.TripleColumns

/-!
# Passing exceptional positions to another check

A list of addresses selects columns for a possibly stronger test.
The proof only needs that each deferred address occurs in the
result. Neither uniqueness nor ordering is assumed.
-/

public section

namespace ConductorDescent.SharedSigns

open DigitCheck

open Triples (read mem_read)

/-- Bits of the addresses deferred to a later test. -/
@[expose]
def delayed : List ℕ → ℕ
  | [] => 0
  | i :: is => 2 ^ i ||| delayed is

/-- Read the indicated bits in list order. -/
@[expose]
def gather (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => spliceBits 1 (if x.testBit i then 1 else 0) (gather x is)

/-- Gather all masks at the indicated addresses. -/
@[expose]
def subset (is : List ℕ) (A : ℕ → ℕ) (i : ℕ) := gather (A i) is

variable {p : ℕ} {is : List ℕ}

theorem delayed_bit : (delayed is).testBit p = true ↔ p ∈ is := by
  induction is with
  | nil => simp [delayed]
  | cons i is ih =>
    rw [delayed, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      ih, List.mem_cons]
    simp [eq_comm]

theorem listed (h : p ∈ is) :
    ∃ o < is.length, ∀ x, (gather x is).testBit o = x.testBit p := by
  induction is with
  | nil => simp at h
  | cons i is ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨0, by simp, fun x => ?_⟩
      rw [gather, splice_low (show 0 < 1 by decide)]
      cases x.testBit p <;> decide
    obtain ⟨o, ho, he⟩ := ih h
    refine ⟨1 + o, by simp only [List.length_cons]; omega, fun x => ?_⟩
    rw [gather, splice_high, he]

theorem subset_read (h : p ∈ is) :
    ∃ o < is.length, ∀ A, read (subset is A) o = read A p := by
  obtain ⟨o, ho, he⟩ := listed h
  refine ⟨o, ho, fun A => ?_⟩
  ext i
  rw [mem_read, mem_read, subset, he]

end ConductorDescent.SharedSigns
