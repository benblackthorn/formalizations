module

public import ConductorDescent.Interval.CubicQueries

/-!
# Transporting the equations to a parametrization

Only active slots are read. Thus an assignment on the
free parameters representing the active slots satisfies
the same equations as the original solution.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine Lift

variable {n : Spot → ℕ} {v w : Key → F}

theorem expression_congr (eq : restrict n v = restrict n w) (g : Form) :
    expression n v g = expression n w g := by rw [expression,expression,eq]

theorem valid_of (h : Valid n v) (eq : restrict n v = restrict n w) : Valid n w := by
  have e : v none = w none := congrFun eq none
  intro sq q
  have t : term n v sq q = term n w sq q := by
    ext s
    rcases q with ⟨b,x⟩ | ⟨r,up,c⟩ <;> simp only [term,Y,X,e,eq]
  rw [equation,← t]
  exact h _ _

end ConductorDescent.Interval.Cubic
