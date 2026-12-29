module

public import BHP3DiagonalSums
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Count the actual repeated labels, independently of comparisons
of polynomial roots or diagonalizability. -/
namespace BHP3Rect.Spectrum.Listed

private theorem regroup (x y : ℕ) (p : Fin 4 → ℕ) (g s : Route → ℕ) :
    (3*x+y) + (∑ k : Fin 4,
      (4*(x+g (direct k)) + 2*(p (remaining k)+s (flip (direct k))))) =
      19*x + y + 2*(∑ i, p i) + (4*(∑ u, g u) + 2*(∑ u, s u)) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [(route_sum g).1, (route_sum s).2, remaining_sum p]
  ring1

private theorem dir_group (f : Point → ℕ) (b : Bool) :
    (∑ d : Dir, f (.inr (d,b))) = ∑ u : Route, rootSum f b u := by
  rw [Fintype.sum_prod_type]; rfl

private theorem fine (f : Point → ℕ) :
    (∑ a : Point, weight a * f a) =
      19*f gauge + f (.inl (.inl true)) + 2*(∑ k : Fin 4, f (.inl (.inr k))) +
        (4*(∑ u, rootSum f false u) + 2*(∑ u, rootSum f true u)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_bool, Fintype.sum_prod_type]
  simp only [sum_bool, Finset.sum_add_distrib]
  change 19*f gauge + 1*f (.inl (.inl true)) +
    (∑ k : Fin 4, 2*f (.inl (.inr k))) +
    ((∑ d : Dir, 4*f (.inr (d,false))) + ∑ d : Dir, 2*f (.inr (d,true))) = _
  simp only [← Finset.mul_sum, one_mul, dir_group]

theorem mass (f : Point → ℕ) :
    (∑ j : Pack, f (addressOf j)) = ∑ a : Point, weight a * f a := by
  rw [coarse, fine]
  exact regroup (f gauge) (f (.inl (.inl true))) (fun k => f (.inl (.inr k)))
    (rootSum f false) (rootSum f true)

theorem fiber (a : Point) :
    (∑ j : Pack, if addressOf j = a then (1 : ℕ) else 0) = weight a := by
  rw [mass (fun i => if i = a then 1 else 0)]
  simp [mul_ite]

theorem pairs_total :
    (∑ i : Pack, ∑ j : Pack, if addressOf j = addressOf i then (1 : ℕ) else 0) = 618 := by
  simp only [fiber]
  rw [mass weight]
  simpa only [pow_two] using size_and_squares.2.2.1

end BHP3Rect.Spectrum.Listed
