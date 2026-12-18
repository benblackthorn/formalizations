module

public import ConductorDescent.Applications.PentagonPile
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reading a sum of binary terms

At each place include just the summands whose coefficients
have that bit. The sum of the places already read, with the
remaining carries at their new place, equals the sum using
the truncated coefficients.
-/

public section

namespace ConductorDescent.Pentagon.Binary

open OddCatalog Nineteen.SignedKeys


/-- Active columns at the k-th place. -/
@[expose]
def taps (f g : Bits) (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => if (g m).testBit k then f m :: taps f g k m else taps f g k m

/-- Run the first n places, retaining the last bit and all pending carries. -/
@[expose]
def pile (f g : Bits) (m : ℕ) : ℕ → ℕ × List ℕ
  | 0 => (0, [])
  | k+1 => compress (taps f g k m ++ (pile f g m k).2)

/-- Compute a linear form in the input bits, one row at a time in parallel. -/
@[expose]
def weighted (f g : Bits) (m : ℕ) : Bits := fun k => (pile f g m (k+1)).1

variable {i n : ℕ}

theorem fill_bit (hi : i < width) (w j : ℕ) :
    (fill w j).testBit i = w.testBit j := by
  cases h : w.testBit j <;> simp [fill, h, space_bit hi]

private theorem tally_taps (f g : Bits) (k m i : ℕ) :
    tally i (taps f g k m) = ∑ j ∈ Finset.range m,
      if (f j).testBit i then digit ((g j).testBit k) else 0 := by
  induction m with
  | zero => simp [taps, tally]
  | succ m ih =>
    rw [taps, Finset.sum_range_succ, ← ih]
    cases hg : (g m).testBit k <;> cases hf : (f m).testBit i <;>
      simp [hf, tally, digit, Nat.add_comm]

private theorem partial_weight (hi : i < width) (f g : Bits) (m n : ℕ) :
    value (weighted f g m) n i + 2^n * tally i (pile f g m n).2 =
      ∑ j ∈ Finset.range m, if (f j).testBit i then value (fill (g j)) n i else 0 := by
  induction n with
  | zero => simp [pile, value, rank, tally]
  | succ n ih =>
    have he := tally_compress i (taps f g n m ++ (pile f g m n).2)
    rw [tally_append] at he
    rw [read_next, weighted, pile, pow_succ, Nat.mul_assoc, Nat.add_assoc,
      ← Nat.mul_add, he, Nat.mul_add, Nat.add_comm (2^n * tally i (taps f g n m)),
      ← Nat.add_assoc, ih, tally_taps, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [read_next, fill_bit hi]
    split <;> simp

theorem read_weighted (hi : i < width) (f g : Bits) (m : ℕ)
    (hg : ∀ j < m, g j < 2^n)
    (ht : (∑ j ∈ Finset.range m, if (f j).testBit i then g j else 0) < 2^n) :
    value (weighted f g m) n i =
      ∑ j ∈ Finset.range m, if (f j).testBit i then g j else 0 := by
  have he := partial_weight hi f g m n
  have hh := Finset.sum_congr (s₁ := Finset.range m) rfl
    (fun j hj => congrArg (fun v => if (f j).testBit i then v else 0)
      (read_fill hi (hg j (Finset.mem_range.mp hj))))
  rw [hh] at he
  have hz : tally i (pile f g m n).2 = 0 := by
    by_contra! hn
    have hb := Nat.mul_le_mul_left (2^n) (Nat.pos_of_ne_zero hn)
    rw [Nat.mul_one] at hb
    omega
  rwa [hz, Nat.mul_zero, Nat.add_zero] at he

end ConductorDescent.Pentagon.Binary
