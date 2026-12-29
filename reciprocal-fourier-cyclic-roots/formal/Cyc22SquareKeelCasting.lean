module

public import Cyc22SquareKeelMarks65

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

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- Row parameters whose mode is b. -/
abbrev Face (b : Bool) := {x : Crew // rowMode x=b}
/-- Column frames whose mode is d. -/
abbrev Rear (d : Bool) := {y : Reel // highMode y=d}

/-- A row parameter, a column frame and a table index for their two modes. -/
abbrev Casting (b d : Bool) := Face b × Rear d × Fin (batch b d)

set_option maxRecDepth 4096 in
theorem face_card (b : Bool) :
    Fintype.card (Face b) = (if b then 220 else 110) := by
  cases b <;> decide +kernel

set_option maxRecDepth 4096 in
theorem rear_card (d : Bool) :
    Fintype.card (Rear d) = (if d then 220 else 110) := by
  cases d <;> decide +kernel

/-- Construct the pair of shores specified by a row, a frame and the indexed table entry. -/
@[expose] def write65 (b d : Bool) (u : Casting b d) : Cell :=
  print65 u.1.val u.2.1.val (ticket b d u.2.2).1 (ticket b d u.2.2).2

theorem issued65 {q : ℂ} (hq : IsPrimitiveRoot q 22) (b d : Bool)
    (u : Casting b d) : write65 b d u ∈ tier q 6 5 := by
  obtain ⟨h,g,_⟩ := sound_row b d u.2.2
  unfold write65
  apply print65_paid hq _ _ h g
  rw [u.1.property]
  exact stamp_of_hit (hit_every b d u.2.2)

theorem same_address {b d b' d' : Bool} (u : Casting b d) (v : Casting b' d')
    (h : write65 b d u=write65 b' d' v) :
    u.1.val=v.1.val ∧ u.2.1.val=v.2.1.val ∧
    frameData (ticket b d u.2.2)=frameData (ticket b' d' v.2.2) := by
  obtain ⟨l,z,s⟩ := sound_row b d u.2.2
  obtain ⟨k,w,t⟩ := sound_row b' d' v.2.2
  obtain ⟨a,f,c,r,n⟩ := recover65 l k z w
    (u.2.1.property.trans s.symm) (v.2.1.property.trans t.symm) h
  exact ⟨a,f,Prod.ext c (Prod.ext r n)⟩

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
