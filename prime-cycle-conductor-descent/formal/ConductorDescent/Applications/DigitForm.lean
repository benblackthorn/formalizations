module

public import ConductorDescent.Applications.DigitOuter

/-!
# Summing the squared contributions

The full form of a list is the sum of the forms of its
entries. A mask suppresses a whole contribution at once.
-/

public section

namespace ConductorDescent.DigitCheck

variable {w p d : ℕ}

theorem form_plus (w p d : ℕ) (x z : Lanes) (y : Word) :
    form w p d (plus x z) y = form w p d x y + form w p d z y := by
  simp only [form, coeff, at_plus, add_mul, Finset.sum_add_distrib]

theorem form_total (w p d m : ℕ) (f : ℕ → Lanes) (y : Word) :
    form w p d (total f m) y = ∑ k ∈ Finset.range m, form w p d (f k) y := by
  induction m with
  | zero => simp [form, coeff, total, at_blank]
  | succ m ih => rw [total, form_plus, ih, Finset.sum_range_succ]

theorem form_retain (hp : p < w) (x : Lanes) (g : ℕ) (y : Word) :
    form w p d (retain (repeatBits w (d * d) g) x) y =
      if g.testBit p then form w p d x y else 0 := by
  have hx (i : ℕ) (hi : i < d) (j : ℕ) (hj : j < d) :
      coeff w p (i * d + j) (retain (repeatBits w (d * d) g) x) =
        if g.testBit p then coeff w p (i * d + j) x else 0 := by
    have hb := field_bound hj hi
    rw [coeff, at_retain, repeat_bit hp hb]
    rfl
  split
  · rename_i he
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [hx i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj), ite_eq_left he]
  rename_i he
  apply Finset.sum_eq_zero
  intro i hi
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hx i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj), ite_eq_right he, zero_mul,
    zero_mul]

end ConductorDescent.DigitCheck
