module

public import ConductorDescent.Statements.NineteenCirculants
import ConductorDescent.Support.Nineteen.CirculantFacts
import ConductorDescent.Interval.NineteenMoment

/-!
# The four-entry square and its collisions
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

private theorem sites (a t : Time) : inverseSites a t = Interval.Nineteen.both a t := by
  simp only [inverseSites,Interval.Nineteen.both,Interval.Nineteen.pulse]
  split_ifs <;> rfl

private theorem repeated (a b t : Time) : doubled a b t = Interval.Nineteen.doubled a b t := by
  rw [doubled,sites,sites]
  rfl

private theorem opposite (a b t : Time) : crossed a b t = Interval.Nineteen.crossed a b t := by
  rw [crossed,sites,sites]
  rfl

/-- Check positions independently of the row values. In additive coordinates
an intersection reads ±2a = ±a ±b or ±2b = ±a ±b. -/
private theorem collisions :
    ∀ a b : Time, a ≠ 1 → b ≠ 1 → a ≠ b → a ≠ b⁻¹ →
      ((∃ t, doubled a b t ≠ 0 ∧ crossed a b t ≠ 0) →
        b = a ^ 3 ∨ b = (a ^ 3)⁻¹ ∨ a = b ^ 3 ∨ a = (b ^ 3)⁻¹) ∧
      ¬ ((b = a ^ 3 ∨ b = (a ^ 3)⁻¹) ∧ (a = b ^ 3 ∨ a = (b ^ 3)⁻¹)) := by
  decide +kernel

end Order19

/-- The exact square formula, collision restrictions and fourth moment.
For an inverse pair at a, the choices b = ±3a and 3b = ±a are disjoint. -/
theorem fourth_moment_at_nineteen :
  ∀ Y a b, FourEntries Y a b →
    (∀ t, squareRow Y t = (if t = 1 then 4 else 0) + doubled a b t - 2 * crossed a b t) ∧
    ((∃ t, doubled a b t ≠ 0 ∧ crossed a b t ≠ 0) →
      b = a ^ 3 ∨ b = (a ^ 3)⁻¹ ∨ a = b ^ 3 ∨ a = (b ^ 3)⁻¹) ∧
    ¬ ((b = a ^ 3 ∨ b = (a ^ 3)⁻¹) ∧ (a = b ^ 3 ∨ a = (b ^ 3)⁻¹)) ∧
    (∑ t, doubled a b t * crossed a b t) ≤ 2 ∧
    28 ≤ ∑ t, (squareRow Y t) ^ 2 ∧
    (SquareBound Y → 49 * (∑ t, (squareRow Y t) ^ 2) ≤ 1280) ∧ 1280 < 49 * (28 : ℤ) := by
  intro Y a b h
  have p := four_iff.mp h
  obtain ⟨hit,apart⟩ := collisions a b p.left p.right p.different p.opposite
  refine ⟨?_,hit,apart,?_,p.moment,?_,by decide⟩
  · intro t
    rw [repeated,opposite]
    change Interval.Nineteen.action Y Y t = _
    rw [p.square,Interval.Nineteen.pulse]
    split_ifs <;> simp
  · simp only [repeated,opposite]
    exact p.overlap
  intro bound
  have high := bound.integral Y
  rw [p.mass] at high
  exact high

theorem fourth_moment_at_nineteen_statement : FourthMomentAtNineteen :=
  fourth_moment_at_nineteen

end ConductorDescent.Statements
