module

public import Cyc22SquareKeelFacts

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport hiding Code

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

/-- Cell formed from the transformed front and rear supports. -/
@[expose] def issue (x : HalfFrame) (b : Bool) (g : Code) (a : Head) (Z : FourSet) : Cell :=
  (front x Z,rear b g a)

theorem read_issue (q : ℂ) (x : HalfFrame) (b : Bool) (g : Code)
    {a : Head} {Z : FourSet} (h : sortedData a Z) :
    issue x b g a Z ∈ tier q 7 6 ↔ (block q (front x Z) (rear b g a)).rank<9 := by
  obtain ⟨l,u,w⟩ := front_size x h.2
  obtain ⟨r,v,c⟩ := rear_size b g h.1
  rw [tier_read,positive_nine]
  constructor
  · exact fun t => t.1.2.2.2.2
  · intro rank
    exact ⟨⟨l,r,show high (rear b g a)<high (front x Z) by omega,
      show shared (rear b g a)<low (front x Z) by omega,rank⟩,u,v⟩

theorem issue_necessary {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {x : HalfFrame} {b : Bool} {g : Code} {a : Head} {Z : FourSet}
    (h : sortedData a Z) (p : issue x b g a Z ∈ tier q 7 6) :
    a.first=0 ∧ passes a.profile Z=true := by
  have rank := (read_issue q x b g h).mp p
  rw [front,rear,bed_rank hq] at rank
  exact tests (twist_primitive hq _ _) (bed_read _ _ _) (bed_read _ _ _) h rank

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
