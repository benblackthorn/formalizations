module

public import ConductorDescent.Interval.ShapeApply
import ConductorDescent.Interval.ShapeValid
import ConductorDescent.Interval.ShapeSmall
import ConductorDescent.Interval.ShapeLarge
import Mathlib.Tactic.IntervalCases

/-!
# Every four-slot label system lifts at the large endpoint

A nonzero obstruction would lead to a paired three-coordinate system
over a prime from eleven to thirty-one. Each such system has already
been lifted or ruled out by the incidence tests.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p q j : ℕ} {G : Type u} [Group G] [Fintype G]
  {W V : G → ℂ} {A : Marked k p (Fin 3) W} {B : Marked k p (Fin 3) V}

private theorem checked (qp : q.Prime) (lo : 11 ≤ q) (hi : q ≤ 31) :
    ∀ w, all w q := by
  have cases : q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 := by
    interval_cases q <;> first | exact False.elim (by revert qp; decide) | simp
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked11
  · exact checked13
  · exact checked17
  · exact checked19
  · exact checked23
  · exact checked29
  exact checked31

theorem no_obstruction (qp : q.Prime) (lo : 11 ≤ q) (hi : q ≤ 31)
    (h : Arranged k p q) : False :=
  valid qp h (checked qp lo hi)

/-- A representation of every nonzero labeling at the endpoint. -/
theorem span (pp : p.Prime) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G) (l : IsRow k W) (r : IsRow k V)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j p (correctedList W V t))
    (active : ∃ i, pair A.code B.code i ≠ 0) : Spanned p (pair A.code B.code) := by
  by_contra bad
  obtain ⟨q, qp, low, high, h⟩ := apply_tests pp least lo n ft l r cyc active bad
  exact no_obstruction qp low high h

end ConductorDescent.Interval.Shape
