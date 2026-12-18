module

public import ConductorDescent.Applications.NativeFibres
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two moments of a flat row

The exceptional size of the zero class determines the first
moment. In the second moment it leaves two square sums and
a cyclic sum of pairwise products of the five class sums.
-/

public section

namespace ConductorDescent.Nineteen

variable {u : Word}

theorem sum_five (f : ZMod 5 → ZMod 19) :
    ∑ c, f c = f 0 + (f 1 + f 2 + f 3 + f 4) := by
  let g : Fin 5 → ZMod 19 := f
  change (∑ c, g c) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  rfl

private theorem weighted_left (h : Flat u) (d : ZMod 5) (f : ZMod 5 → ZMod 19) :
    ∑ c, (sites u c).card * f (c+d) = 4 * (∑ i, f i) - f d := by
  simp only [h.card, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [show (∑ c, f (c+d)) = ∑ c, f c from Equiv.sum_comp (Equiv.addRight d) f]
  simp

private theorem weighted_right (h : Flat u) (d : ZMod 5) (f : ZMod 5 → ZMod 19) :
    ∑ c, (sites u (c+d)).card * f c = 4 * (∑ i, f i) - f (-d) := by
  simp only [h.card, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, add_eq_zero_iff_eq_neg]
  simp

theorem Flat.linear (h : Flat u) (d : ZMod 5) :
    moment u 1 d = centre u (-d) - centre u d := by
  rw [moment_fibres]
  simp only [pow_one, pair_counts]
  rw [Finset.sum_sub_distrib, weighted_left h d (centre u), weighted_right h d (centre u)]
  ring

theorem Flat.quadratic (h : Flat u) (d : ZMod 5) :
    moment u 2 d = -(squares u d + squares u (-d)) -
      2 * ∑ c, centre u c * centre u (c+d) := by
  rw [moment_fibres]
  simp only [pair_squares, mul_assoc]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    weighted_left h d (squares u), weighted_right h d (squares u), squares_zero,
    ← Finset.mul_sum]
  ring

theorem Flat.quadratic_zero (h : Flat u) (h0 : centre u 0 = 0) :
    moment u 2 0 = -(2 * squares u 0 + 2 * (centre u 1 + centre u 4)^2 +
      moment u 1 1 ^ 2 + moment u 1 2 ^ 2) := by
  have hs := centres_zero u
  rw [sum_five, h0, zero_add] at hs
  have he : centre u 3 = -(centre u 1 + centre u 2 + centre u 4) := by
    rw [← add_eq_zero_iff_eq_neg, ← hs]
    ring
  rw [h.quadratic, neg_zero, h.linear, h.linear, sum_five,
    show (-1 : ZMod 5) = 4 by decide, show (-2 : ZMod 5) = 3 by decide]
  simp only [add_zero, h0, he]
  ring

theorem Flat.quadratic_one (h : Flat u) (h0 : centre u 0 = 0) :
    moment u 2 1 = -(squares u 1 + squares u 4) -
      2 * (centre u 1 * centre u 2 + centre u 2 * centre u 3 + centre u 3 * centre u 4) := by
  rw [h.quadratic, show (-1 : ZMod 5) = 4 by decide, sum_five, h0,
    show (1 : ZMod 5)+1 = 2 by decide, show (2 : ZMod 5)+1 = 3 by decide,
    show (3 : ZMod 5)+1 = 4 by decide, show (4 : ZMod 5)+1 = 0 by decide, h0]
  ring

end ConductorDescent.Nineteen
