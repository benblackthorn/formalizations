module

public import Cyc22SquareRepeatBound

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

theorem loss_budget {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {m : ℕ} {p : Cell} (h : p∈admitted m m) :
    m≤(block q p.1 p.2).rank+(low p.2-low p.1) ∧
    m≤(block q p.1 p.2).rank+(low p.1-shared p.2) ∧
    2*low p.2≤m := by
  obtain ⟨l,r⟩ := contained_ranks hq h
  obtain ⟨a,b⟩ := width_cards h
  have x := (figures p.1).1
  obtain ⟨y,s,_⟩ := figures p.2
  omega

theorem twice_budget {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {m : ℕ} {p : Cell} (h : p∈admitted m m) :
    4*m≤4*(block q p.1 p.2).rank+m := by
  obtain ⟨a,b,c⟩ := loss_budget hq h
  omega

end Singleton

end Regular

end Grading

end Cyc22.Rect
