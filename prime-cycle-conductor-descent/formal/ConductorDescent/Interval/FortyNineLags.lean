module

public import ConductorDescent.Interval.FortyNineRows
import ConductorDescent.Interval.MotionProducts
import ConductorDescent.Interval.Test

/-!
# Every corrected cycle retains its zero sum

On each original cycle the seventh powers coincide. The
comparison equations therefore make the change in phase
constant on the whole cycle, including both corrections
when they occur.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {G : Type u} {k j : ℕ} {W V : G → ℂ} (A : Marked k 7 (Fin 3) W)
    (B : Marked k 7 (Fin 3) V) (u : Place → Label (7 * k))

private theorem product (z : Fin 3 → Label (7 * k)) (l : IsRow k W)
    (a : IsRow 49 (shifted A z)) (x y : G) :
    shifted A z x * star (shifted A z y) =
      W x * star (W y) * (value (gap z (A.slots.slot x) (A.slots.slot y)))⁻¹ := by
  rw [star_eq_inv A.hk (l _), star_eq_inv (by decide : 49 ≠ 0) (a _),
    shifted, shifted, gap, value_sub]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  simp only [mul_assoc, mul_comm, mul_left_comm]

variable [Group G]

private theorem change_lag (l : IsRow k W) (r : IsRow k V)
    (a : IsRow 49 (shifted A (u ∘ Sum.inl))) (b : IsRow 49 (shifted B (u ∘ Sum.inr)))
    (t : G) (i : Option G ⊕ Option G) :
    correctedList (shifted A (u ∘ Sum.inl)) (shifted B (u ∘ Sum.inr)) t i =
      correctedList W V t i * (value (edge u (location A.slots B.slots t i)))⁻¹ := by
  rcases i with (_ | x) | (_ | x)
  · simp [edge, location, gap, value_zero, correctedList, completedRow]
  · exact product A _ l a _ _
  · simp [edge, location, gap, value_zero, correctedList, completedRow]
  · exact product B _ r b _ _

theorem normalized [Fintype G] (l : IsRow k W) (r : IsRow k V)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j 7 (correctedList W V t))
    (fit : Fits (pair A.code B.code) u)
    (power : ∀ i, (49 : ℕ) • u i = (7 : ℕ) • includeLabels A.hk (pair A.code B.code i)) :
    (shifted A (u ∘ Sum.inl), shifted B (u ∘ Sum.inr)) ∈ normalizedPairs 49 G := by
  have a := alphabet A (u ∘ Sum.inl) (fun i => power (.inl i))
  have b := alphabet B (u ∘ Sum.inr) (fun i => power (.inr i))
  refine ⟨⟨a, b, fun t ne => ?_⟩, shifted_sum _ _, shifted_sum _ _⟩
  have read := old A B A.slots B.slots l r rfl rfl t
  have zero := vanish (by decide : 1 < 7) (cyc t ne)
    (fun i => (value (edge u (location A.slots B.slots t i)))⁻¹) (fun i j e => by
      rw [fit _ _ (value_injective ((read i).trans (e.trans (read j).symm)))])
  rw [sum_congr rfl (fun i _ => (change_lag A B u l r a b t i).symm), corrected_sum] at zero
  exact eq_neg_of_add_eq_zero_right zero

end ConductorDescent.Interval.FortyNine
