module

public import Cyc22SquareKeelRigImage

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

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- Row parameters consisting of a layer bit, a translation and one of fifteen scale indices. -/
abbrev Crew := Bool × Key × Fin 15

/-- The translation and scale of the row parameter x. -/
@[expose] def CrewKey (x : Crew) : Code :=
  (x.2.1,⟨Harbor.shortScale x.2.2,Harbor.short_scale x.2.2⟩)

/-- The mode assigned to the scale index of x. -/
@[expose] def rowMode (x : Crew) := Harbor.shortMode x.2.2

/-- The row shore obtained by moving the complementary keys and the anchor triple by x. -/
@[expose] def front65 (x : Crew) (Z : FiveSlots) : Shore :=
  bed x.1 (travel (CrewKey x) Z.keysᶜ)
    (travel (CrewKey x) (row3 (Harbor.anchor (rowMode x))))

theorem short_travel (x : Crew) :
    travel (CrewKey x) (row3 (Harbor.anchor (rowMode x))) =
      Harbor.shortSheet x.2.1 x.2.2 := by
  have e : moveKey (CrewKey x)=fun t => x.2.1 + Harbor.shortScale x.2.2*t := by
    funext t
    exact add_comm _ _
  rw [travel,e]; rfl

theorem front_sizes (x : Crew) {Z : FiveSlots} (z : rising Z) :
    (front65 x Z).card=9 ∧ high (front65 x Z)=6 ∧ low (front65 x Z)=3 := by
  have k := (five_keys z).1
  have h := eleven_keys Z.keys
  have a : (Z.keysᶜ).card=6 := by omega
  have r := row_size (Harbor.every_anchor (rowMode x))
  have card : (front65 x Z).card=9 := by
    rw [front65,bed_size,moved_card,moved_card,a,r]
  have long : high (front65 x Z)=6 := by
    rw [front65,(bed_view _ _ _).1,moved_card,moved_card,a,r]; decide
  have s := (figures (front65 x Z)).1
  exact ⟨card,long,by omega⟩

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
