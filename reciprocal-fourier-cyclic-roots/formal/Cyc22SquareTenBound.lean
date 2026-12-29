module

public import Cyc22SquareBudgetBound
import Cyc22SquareRankBothGeometry
public import Cyc22SquareTwoLayers

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

theorem ten_minor {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (p : Cell) (h : p∈admitted 10 10) : 8≤(block q p.1 p.2).rank := by
  have a := twice_budget hq h
  omega

theorem ten_two {q : ℂ} (hq : IsPrimitiveRoot q 22) : twoCap q 10 := by
  intro p h
  have a := on_both_rank hq (ten_minor hq) p h
  omega

theorem ten_original {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    Wt q 10=((losses q 10).card:ℤ)+((twiceLost q 10).card:ℤ) :=
  twice_sum q 10 (ten_two hq)

theorem second_loss {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {p : Cell} (h : p∈admitted 10 10) (t : (block q p.1 p.2).rank=8) :
    (low p.1=2 ∧ shared p.2=0 ∧ (low p.2=4 ∨ low p.2=5)) ∨
    (low p.1=3 ∧ shared p.2≤1 ∧ low p.2=5) := by
  obtain ⟨a,b,c⟩ := loss_budget hq h
  omega

end Singleton

end Regular

end Grading

end Cyc22.Rect
