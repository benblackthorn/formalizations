module

public import ConductorDescent.Applications.OddRoster

/-!
# Consecutive numbers for the 327 pairs

Each record contains a proposed pair and its address in the
roster. Reconstructing the columns of selected indices verifies
coverage independently of the order of the records.
-/

public section

namespace ConductorDescent.DigitCheck

open OddCatalog

/-- One proposed 82-bit record. -/
@[expose]
def record (n : ℕ) : ℕ :=
  (ColumnBank.column proposal (30 + n / 32) >>> (82 * (n % 32))) &&& (2 ^ 82 - 1)

/-- First index in the centered mask list. -/
@[expose]
def index (n : ℕ) : ℕ := record n >>> 64

/-- Difference between the two indices. -/
@[expose]
def gap (n : ℕ) : ℕ := (record n >>> 62) &&& 3

/-- The relative multiplier. -/
@[expose]
def factor (n : ℕ) : ℕ := (record n >>> 58) &&& 15

/-- One record's address in the roster. -/
@[expose]
def address (n : ℕ) : (_ : ℕ) × (_ : ℕ) × ℕ := ⟨gap n, factor n - 1, index n⟩

/-- Indices addressed with the given offset and multiplier. -/
def visited (k d : ℕ) : ℕ :=
  Plane.anyBit (fun n => if gap n = k ∧ factor n = d then 1 <<< index n else 0) 327

private theorem check : ∀ k : Fin 4, ∀ d : Fin 14,
    visited k (d.val + 1) = selected (d.val + 1) k := by decide +kernel

theorem reaches {r : (_ : ℕ) × (_ : ℕ) × ℕ} (hr : r ∈ roster) :
    ∃ n < 327, address n = r := by
  obtain ⟨k, d, i⟩ := r
  simp only [roster, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hr
  have hx := hr.2.2.2
  rw [← check ⟨k, hr.1⟩ ⟨d, hr.2.1⟩, visited, Plane.anyBit_iff] at hx
  obtain ⟨n, hn, he⟩ := hx
  split at he
  · rename_i h
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_iff] at he
    refine ⟨n, hn, ?_⟩
    simp only [address, h.1, h.2, Nat.add_sub_cancel, he]
  simp at he

end ConductorDescent.DigitCheck
