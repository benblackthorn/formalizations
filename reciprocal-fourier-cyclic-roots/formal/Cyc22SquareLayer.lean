module

public import Cyc22SquareValue

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

/-- Unsigned count is legitimate only with the one-loss rank bound. -/
@[expose] def simple (q : ℂ) (m : ℕ) : Prop :=
  ∀ p∈losses q m, m≤(subFourier q p.1 p.2).rank + 1

theorem indicator (T : Finset Cell) (P : Cell → Prop) [DecidablePred P] :
    (∑ p∈T, if P p then (1:ℤ) else 0) = ((T.filter P).card:ℤ) := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

end Regular

end Grading

end Cyc22.Rect
