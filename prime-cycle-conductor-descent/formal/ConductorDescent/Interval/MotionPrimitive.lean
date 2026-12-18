module

public import ConductorDescent.Interval.MotionEdges

/-!
# Dividing an integral vector by its content

Descend on the magnitude of a selected nonzero coordinate. Each
division preserves every homogeneous comparison.
-/

public section

namespace ConductorDescent.Interval.Motion

universe u v

open Boundary Finset Labels
open scoped Classical

variable {k : ℕ} {x : Place → Label k} {u : Place → ℤ} {j : Place}

/-- The six entries have no nontrivial common natural divisor. -/
@[expose]
def Reduced (z : Place → ℤ) : Prop :=
  ∀ d : ℕ, (∀ i, (d : ℤ) ∣ z i) → d = 1

theorem reduce (fit : Fits x u) (nz : u j ≠ 0) :
    ∃ z : Place → ℤ, Fits x z ∧ Reduced z ∧ ∃ d : ℤ, d ≠ 0 ∧ u = d • z := by
  generalize h : (u j).natAbs = m
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    by_cases good : Reduced u
    · exact ⟨u, fit, good, 1, one_ne_zero, (one_smul _ _).symm⟩
    unfold Reduced at good
    push Not at good
    obtain ⟨d, all, ne⟩ := good
    choose v eq using all
    have same : u = (d : ℤ) • v := funext eq
    have nonzero : (d : ℤ) ≠ 0 := fun bad => nz (by rw [eq, bad, zero_mul])
    have nz' : v j ≠ 0 := fun bad => nz (by rw [eq, bad, mul_zero])
    have lt : (v j).natAbs < m := by
      rw [← h, eq, Int.natAbs_mul, Int.natAbs_natCast]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < d)
        (Int.natAbs_pos.mpr nz')
    rw [same] at fit
    obtain ⟨z, ok, r, a, na, repr⟩ := ih _ lt (fit.divide nonzero) nz' rfl
    exact ⟨z, ok, r, d * a, mul_ne_zero nonzero na, by rw [mul_smul, ← repr, ← same]⟩

end ConductorDescent.Interval.Motion
