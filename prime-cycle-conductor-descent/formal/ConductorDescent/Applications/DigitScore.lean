module

public import ConductorDescent.Applications.DigitBroadcast
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Evaluating a packed coefficient row

For a fixed position inside each field, a row is a linear
form over the field of five elements. All subsequent row
operations are checked by this evaluation.
-/

public section

namespace ConductorDescent.DigitCheck

/-- An infinite vector. Each score uses a finite initial segment. -/
abbrev Word := ℕ → ZMod 5

/-- Evaluate the first n coefficients at one position. -/
@[expose]
def score (w p n : ℕ) (v : Lanes) (x : Word) : ZMod 5 :=
  ∑ j ∈ Finset.range n, coeff w p j v * x j

/-- Every indicated form vanishes at x. -/
@[expose]
def Satisfies (w p n m : ℕ) (M : ℕ → Lanes) (x : Word) : Prop :=
  ∀ i < m, score w p n (M i) x = 0

variable {w p n : ℕ}

theorem score_blank (w p n : ℕ) (x : Word) : score w p n blank x = 0 := by
  simp [score, coeff, at_blank]

theorem score_diff (w p n : ℕ) (u v : Lanes) (x : Word) :
    score w p n (diff u v) x = score w p n u x - score w p n v x := by
  simp only [score, coeff, at_diff, sub_mul, Finset.sum_sub_distrib]

theorem score_minus (w p n : ℕ) (u : Lanes) (x : Word) :
    score w p n (minus u) x = -score w p n u x := by
  simp only [score, coeff, at_minus, neg_mul, Finset.sum_neg_distrib]

theorem score_select (hp : p < w) (g : ℕ) (u v : Lanes) (x : Word) :
    score w p n (select (repeatBits w n g) u v) x =
      if g.testBit p then score w p n u x else score w p n v x := by
  split
  · rename_i h
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [coeff, at_select, repeat_bit hp (Finset.mem_range.mp hj), ite_eq_left h]
    rfl
  rename_i h
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff, at_select, repeat_bit hp (Finset.mem_range.mp hj), ite_eq_right h]
  rfl

theorem score_times (hp : p < w) (u v : Lanes) (x : Word) :
    score w p n (times (broadcast w n u) v) x = u.atBit p * score w p n v x := by
  rw [score, score, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he := coeff_broadcast hp (Finset.mem_range.mp hj) u
  unfold coeff at *
  rw [at_times, he, mul_assoc]

theorem score_total (w p n m : ℕ) (M : ℕ → Lanes) (x : Word) :
    score w p n (total M m) x = ∑ i ∈ Finset.range m, score w p n (M i) x := by
  simp only [score, coeff, at_total, Finset.sum_mul]
  exact Finset.sum_comm

end ConductorDescent.DigitCheck
