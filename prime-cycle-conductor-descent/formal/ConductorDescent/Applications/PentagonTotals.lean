module

public import ConductorDescent.Applications.PentagonRoom
public import ConductorDescent.Applications.PentagonLinear
import ConductorDescent.Applications.PentagonCells
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Checking the masses of the time columns

A parent has at most five hundred possible digits in the
tests here. Twelve-bit sums suffice even before any restrictions
on the total number of letters.
-/

public section

namespace ConductorDescent.Pentagon.Check

open Binary Grid OddCatalog Nineteen.SignedKeys


/-- Add a list of three-bit multiplicities. -/
@[expose]
def totalColumns (f : ℕ → Bits) (m : ℕ) := linearForm 3 f (fun _ => 1) m

theorem read_total {i m : ℕ} (hi : i < width) (hm : m ≤ 500) (f : ℕ → Bits) :
    value (totalColumns f m) 12 i = total (fun a => value (f a) 3 i) m := by
  have he : ∑ j ∈ Finset.range m, value (f j) 3 i * 1 < 2^12 := by
    have hb : (∑ j ∈ Finset.range m, value (f j) 3 i) ≤ ∑ _ ∈ Finset.range m, (7 : ℕ) := by
      exact Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (read_lt _ 3 _)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hb
    simp only [mul_one]
    omega
  rw [totalColumns, read_linearForm hi (by decide) _ _ (fun _ _ => by decide) he, total_eq]
  simp only [mul_one]

namespace Sheet

variable (b : Sheet) (s : Stage)

/-- Verify the size of each first child. -/
@[expose]
def sizes :=
  requireAll (fun j => agrees
    (totalColumns (fun d => b.lower (s.position j d)) s.alphabet)
    (fill (12/s.k)) 12) s.k

variable {b : Sheet} {s : Stage} {i : ℕ}

theorem size_ok (hi : i < width) (hq : s.q ≤ 100) (hs : (b.sizes s).testBit i = true)
    (j : ℕ) (hj : j < s.k) : total (s.count (b.code s i) j) s.alphabet = 12/s.k := by
  have hh : s.alphabet ≤ 500 := by rw [Stage.alphabet]; omega
  have ht : 12/s.k < 2^12 := lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have he := (require_bit hi _ _).mp hs j hj
  rw [agrees_bit hi, read_total hi hh, read_fill hi ht] at he
  rw [← he, total_eq, total_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact (read_lower _ _ (Stage.position_lt hj (Finset.mem_range.mp hd))).symm

end Sheet

end ConductorDescent.Pentagon.Check
