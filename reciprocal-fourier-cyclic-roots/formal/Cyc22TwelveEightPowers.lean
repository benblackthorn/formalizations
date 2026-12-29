module

public import Cyc22TwelveEightGenerator

/-! A nontrivial fifth root has five distinct powers on every nonzero base. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {k z : F}

theorem short_power (n : k ≠ 1) (p : k ^ 5 = 1) {m : ℕ} (a : 0 < m) (b : m < 5) :
    k ^ m ≠ 1 := by
  have cases' : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  intro e
  apply n
  rcases cases' with h | h | h | h
  · simpa only [h, pow_one] using e
  · rw [h] at e
    calc
      _ = (k ^ 2) ^ 2 * k := by rw [e, one_pow, one_mul]
      _ = k ^ 5 := by ring
      _ = _ := p
  · rw [h] at e
    calc
      _ = k ^ 5 * k := by rw [p, one_mul]
      _ = (k ^ 3) ^ 2 := by ring
      _ = 1 := by rw [e, one_pow]
  · rw [h] at e
    calc
      _ = k ^ 4 * k := by rw [e, one_mul]
      _ = k ^ 5 := by ring
      _ = _ := p

theorem five_distinct (n : k ≠ 1) (p : k ^ 5 = 1) (hz : z ≠ 0) :
    Function.Injective (fun i : Fin 5 => k ^ i.val * z) := by
  have nz : k ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 5 ≠ 0)] at p
    exact zero_ne_one p
  have ordered {i j : Fin 5} (lt : i.val < j.val) (e : k ^ i.val = k ^ j.val) :
      False := by
    apply short_power n p (m := j.val - i.val) (by omega) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero i.val nz)
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt lt), mul_one, e]
  intro i j eq
  have e : k ^ i.val = k ^ j.val := mul_right_cancel₀ hz eq
  rcases lt_trichotomy i.val j.val with lt | he | gt
  · exact (ordered lt e).elim
  · exact Fin.ext he
  · exact (ordered gt e.symm).elim

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
