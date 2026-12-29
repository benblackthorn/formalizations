module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

public section

/- The grid has no wrap. Only the distance from the minimizing label matters. -/
noncomputable section
namespace BHP9.Packing

/-- A point of the fifteen-dimensional grid with `n` choices on each axis. -/
abbrev Grid (n : ℕ) := Fin 15 → Fin n

variable {n : ℕ}

/-- Absolute difference of two grid coordinates as a natural number. -/
@[expose] def gap (i j : Fin n) : ℕ := i.val - j.val + (j.val - i.val)

/-- Sum of coordinate differences in absolute value on the fifteen-dimensional grid. -/
@[expose] def steps (i j : Grid n) : ℕ := ∑ k, gap (i k) (j k)

/-- Record the side of a reference point and the unsigned distance to it on a finite interval. -/
private def side (j i : Fin n) : Bool × Fin n :=
  (decide (i.val ≤ j.val), ⟨gap i j, by unfold gap; omega⟩)

private theorem side_injective (j : Fin n) : Function.Injective (side j) := by
  intro i k e
  have he := congrArg Prod.fst e
  have hg := congrArg (fun x : Bool × Fin n => x.2.val) e
  change decide (i.val ≤ j.val) = decide (k.val ≤ j.val) at he
  change gap i j = gap k j at hg
  unfold gap at hg
  apply Fin.ext
  by_cases hi : i.val ≤ j.val <;> by_cases hk : k.val ≤ j.val
  · omega
  · simp [hi,hk] at he
  · simp [hi,hk] at he
  · omega

theorem one_lane {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (j : Fin n) :
    (∑ i, ρ ^ gap i j) ≤ 2 / (1 - ρ) := by
  let v : Bool × Fin n → ℝ := fun a => ρ ^ a.2.val
  calc
    _ = ∑ a ∈ Finset.univ.image (side j), v a := by
      rw [Finset.sum_image (side_injective j).injOn]; rfl
    _ ≤ ∑ a, v a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => pow_nonneg h0 a.2.val)
    _ = 2 * ∑ i : Fin n, ρ ^ i.val := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]
    _ ≤ 2 / (1 - ρ) := by
      rw [le_div_iff₀ (sub_pos.mpr h1), mul_assoc,
        Fin.sum_univ_eq_sum_range (fun i => ρ ^ i) n, geom_sum_mul_neg]
      linarith [pow_nonneg h0 n]

theorem lanes {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (j : Grid n) :
    (∑ i : Grid n, ρ ^ steps i j) ≤ (2 / (1 - ρ)) ^ 15 := by
  calc
    _ = ∏ k : Fin 15, ∑ i : Fin n, ρ ^ gap i (j k) := by
      rw [Fintype.prod_sum (κ := fun _ : Fin 15 => Fin n)
        (fun k i => ρ ^ gap i (j k))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact (Finset.prod_pow_eq_pow_sum Finset.univ (fun k => gap (i k) (j k)) ρ).symm
    _ ≤ ∏ _k : Fin 15, 2 / (1 - ρ) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => pow_nonneg h0 _))
        (fun k _ => one_lane h0 h1 (j k))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end BHP9.Packing
end
