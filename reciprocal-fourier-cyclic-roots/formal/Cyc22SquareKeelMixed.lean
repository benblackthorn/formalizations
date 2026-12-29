module

public import Cyc22SquareKeelPocket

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

/-- Cell assembled from the front quadruple and transformed plan profile. -/
@[expose] def printPair (x : HalfFrame) (b : Bool) (g : Code) (a : Plan) (Z : FourSet) : Cell :=
  (front x Z,back b g a)

theorem at_print (q : ℂ) (x : HalfFrame) (b : Bool) (g : Code)
    {a : Plan} {Z : FourSet} (h : usable a Z) :
    printPair x b g a Z ∈ tier q 7 5 ↔ (block q (front x Z) (back b g a)).rank<9 := by
  obtain ⟨l,u,w⟩ := front_size x h.2
  obtain ⟨r,v,c⟩ := back_size b g h.1
  rw [tier_read,positive_nine]
  constructor
  · exact fun t => t.1.2.2.2.2
  · intro rank
    exact ⟨⟨l,r,show high (back b g a)<high (front x Z) by omega,
      show shared (back b g a)<low (front x Z) by omega,rank⟩,u,v⟩

theorem high_screen {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {x : HalfFrame} {b : Bool} {g : Code} {a : Plan} {Z : FourSet}
    (h : usable a Z) (p : printPair x b g a Z ∈ tier q 7 5) :
    a.test=0 ∧ passes a.profile Z=true := by
  have rank := (at_print q x b g h).mp p
  rw [front,back,bed_rank hq] at rank
  exact test_zero (twist_primitive hq _ _) (bed_read _ _ _) (bed_read _ _ _) h rank

theorem print_yes {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (x : HalfFrame) (b : Bool) (g : Code) {a : Plan} {Z : FourSet}
    (h : usable a Z) (ok : complete a.profile Z=true) :
    printPair x b g a Z∈tier q 7 5 := by
  rw [at_print q x b g h,front,back,bed_rank hq]
  obtain ⟨m,n⟩ := asc_keys h.2
  exact positive_at (twist_primitive hq _ _) (bed_read _ _ _) (bed_read _ _ _) h.1.2 m n ok

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
