module

public import ConductorDescent.Interval.MotionProducts
public import ConductorDescent.Interval.MotionFactors
import ConductorDescent.Interval.Test

/-!
# Returning all colour coordinates to the prime alphabet

At each nonidentity lag the inverse rotations are constant on each original
power class. Any further integer motion respecting those classes has
the same property, so each weighted sum still vanishes.
-/

public section

namespace ConductorDescent.Interval.Motion

universe u v

open Boundary Finset Labels
open scoped Classical

variable {k p j : ℕ} {G : Type u} [Group G] [Fintype G] {W V : G → ℂ}
  {S T : Slots p (Fin 3) G} {x : Place → Label k}

private theorem weighted (hp : 1 < p) {t : G}
    (cyc : SplitsIntoCycles j p (correctedList W V t))
    (power : ∀ i, value (edge x (location S T t i)) = correctedList W V t i ^ p)
    (g : Edge → ℂ) (common : ∀ i j, edge x i = edge x j → g i = g j) :
    ∑ i, correctedList W V t i * g (location S T t i) = 0 := by
  apply vanish hp cyc
  intro i l h
  exact common _ _ (value_injective ((power i).trans (h.trans (power l).symm)))

theorem lag_zero (hp : 1 < p) {t : G}
    (cyc : SplitsIntoCycles j p (correctedList W V t))
    (power : ∀ i, value (edge x (location S T t i)) = correctedList W V t i ^ p)
    {u : Place → Label k} (fits : Fits x u)
    (turn : ∀ i, correctedList W V t i = correctedList S.letter T.letter t i *
      value (edge u (location S T t i))) {y : Place → ℤ} (move : Fits x y)
    (z : ℂ) (hz : ‖z‖ = 1) :
    let P := (S.letter, T.letter)
    let U := (S.lift (y ∘ Sum.inl), T.lift (y ∘ Sum.inr))
    autocorrelation (rephase P U z).1 t + autocorrelation (rephase P U z).2 t = -2 := by
  let g := fun e => (value (edge u e))⁻¹ * z ^ edge y e
  have common (i j) (e : edge x i = edge x j) : g i = g j := by
    simp only [g, fits i j e, move i j e]
  let P := (S.letter, T.letter)
  let U := (S.lift (y ∘ Sum.inl), T.lift (y ∘ Sum.inr))
  have eq (i) : correctedList W V t i * g (location S T t i) =
      correctedList (rephase P U z).1 (rephase P U z).2 t i := by
    rw [corrected_rephase P U t hz]
    simp only [P, U, turn, g, difference]
    rw [← mul_assoc, mul_inv_cancel_right₀ (value_ne _)]
  have total := weighted hp cyc power g common
  rw [sum_congr rfl (fun i _ => eq i), corrected_sum] at total
  exact eq_neg_of_add_eq_zero_right total

end ConductorDescent.Interval.Motion
