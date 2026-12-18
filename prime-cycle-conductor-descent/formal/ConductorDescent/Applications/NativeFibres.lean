module

public import ConductorDescent.Applications.NativeMoments
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Moments from the digit classes

Every pair of sites with a given increase in the digit
is counted once, at the difference of its two time indices.
-/

public section

namespace ConductorDescent.Nineteen

private theorem total (u : Word) (f : ZMod 19 → ZMod 19) :
    ∑ d, ∑ i ∈ sites u d, f i = ∑ i, f i := by
  simp only [sites, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem centres_zero (u : Word) : ∑ d, centre u d = 0 :=
  (total u id).trans positions_sum

theorem squares_zero (u : Word) : ∑ d, squares u d = 0 :=
  (total u (fun i => i^2)).trans squares_sum

theorem moment_fibres (u : Word) (r : ℕ) (d : ZMod 5) :
    moment u r d = ∑ c, ∑ i ∈ sites u c, ∑ j ∈ sites u (c+d), (j-i)^r := by
  calc
    _ = ∑ i, ∑ j, if u j - u i = d then (j-i)^r else 0 := by
      simp only [moment, hist, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft i)
        (fun j => if u j - u i = d then (j-i)^r else 0)]
      simp
    _ = _ := by
      symm
      simp only [sites, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sub_eq_iff_eq_add']

theorem pair_counts (u : Word) (c d : ZMod 5) :
    ∑ i ∈ sites u c, ∑ j ∈ sites u d, (j-i) =
      (sites u c).card * centre u d - (sites u d).card * centre u c := by
  simp only [centre, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

theorem pair_squares (u : Word) (c d : ZMod 5) :
    ∑ i ∈ sites u c, ∑ j ∈ sites u d, (j-i)^2 =
      (sites u c).card * squares u d + (sites u d).card * squares u c -
        2 * centre u c * centre u d := by
  simp only [show ∀ j i : ZMod 19, (j-i)^2 = j^2+i^2-2*i*j by intros; ring,
    squares, centre, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.mul_sum (sites u c) _ 2, Finset.sum_mul]
  simp only [Finset.mul_sum]

end ConductorDescent.Nineteen
