module

public import ConductorDescent.Applications.PentagonLags
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod

/-!
# Field samples of two linked arrays

Choose a time character that is not constant and a digit
character that varies inside one pentagon. The transform of
the sum of the two corrected edge counts then vanishes.
-/

public section

namespace ConductorDescent.Pentagon

/-- The two characters of a field sample and their nontriviality. -/
structure Probe (p q m : ℕ) where
  /-- A nonconstant character of the cyclic group of time lags. -/
  time : ZMod m → ZMod p
  /-- A digit character whose restriction to the subgroup killed by five is nontrivial. -/
  letter : Digit q → ZMod p
  time_zero : time 0 = 1
  letter_zero : letter 0 = 1
  time_add : ∀ i j, time (i+j) = time i * time j
  letter_add : ∀ x y, letter (x+y) = letter x * letter y
  time_moves : ∃ a, time a ≠ 1
  letter_moves : ∃ d, 5*d = 0 ∧ letter d ≠ 1

variable {p q m : ℕ} [Fact p.Prime] [NeZero q] [NeZero m]

private theorem cancelling {n : ℕ} [NeZero n] (f g : ZMod n → ZMod p)
    (hf : ∀ x y, f (x+y) = f x * f y)
    {a : ZMod n} (ha : f a ≠ 1) (hg : ∀ x, g (x+a) = g x) :
    ∑ x, f x * g x = 0 := by
  have he : ∑ x, f x * g x = (∑ x, f x * g x) * f a := by
    rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight a)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change f (x+a) * g (x+a) = _
    rw [hf, hg, mul_right_comm]
  exact (mul_eq_zero.mp (show (∑ x, f x * g x) * (f a-1) = 0 by
    rw [mul_sub, mul_one]; exact sub_eq_zero.mpr he.symm)).resolve_right (sub_ne_zero.mpr ha)

variable {F G : Frame q m}

/-- The transform of a charge at the selected characters. -/
@[expose]
def transformed (u : Probe p q m) (F : Frame q m) : ZMod p :=
  ∑ j, u.time j * ∑ d, u.letter d * (charge F j d : ZMod p)

theorem Linked.cancel (h : Linked F G) (u : Probe p q m) :
    transformed u F + transformed u G = 0 := by
  let row (j : ZMod m) (d : Digit q) : ZMod p :=
    (charge F j d : ZMod p) + (charge G j d : ZMod p)
  obtain ⟨a, ha⟩ := u.time_moves
  obtain ⟨b, hb, hb'⟩ := u.letter_moves
  have he (j : ZMod m) :
      ∑ d, u.letter d * row (j+a) d = ∑ d, u.letter d * row j d := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    apply cancelling u.letter (fun d => row (j+a) d - row j d) u.letter_add hb'
    intro d
    have hh := h (j+a) j (d+b) d (by rw [mul_add, hb, add_zero])
    have ht := congrArg (fun z : ℤ => (z : ZMod p)) hh
    simp only [Int.cast_add, Int.cast_sub] at ht
    dsimp only [row]
    rw [add_sub_add_comm, ht, add_sub_add_comm]
  rw [transformed, transformed, ← Finset.sum_add_distrib]
  simp_rw [← mul_add, ← Finset.sum_add_distrib, ← mul_add]
  exact cancelling u.time (fun j => ∑ d, u.letter d * row j d) u.time_add ha he

end ConductorDescent.Pentagon
