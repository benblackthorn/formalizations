module

public import Cyc22SquareKeelBeds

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

/-- Affine action of the slope and translation on a residue. -/
@[expose] def moveKey (g : Code) (x : Key) := g.2.val*x+g.1

/-- Image of a residue set under the affine code. -/
@[expose] def travel (g : Code) (X : Finset Key) := X.image (moveKey g)

theorem move_injective (g : Code) : Function.Injective (moveKey g) := by
  intro x y h
  unfold moveKey at h
  exact mul_left_cancel₀ g.2.property (add_right_cancel h)

theorem full_move (g : Code) (t : Key) : ∃ x, moveKey g x=t := by
  refine ⟨g.2.val⁻¹*(t-g.1),?_⟩
  rw [moveKey,←mul_assoc,mul_inv_cancel₀ g.2.property,one_mul,sub_add_cancel]

theorem moved_card (g : Code) (X : Finset Key) : (travel g X).card=X.card :=
  Finset.card_image_of_injective _ (move_injective g)

theorem at_key (g : Code) (X : Finset Key) (x : Key) :
    moveKey g x∈travel g X ↔ x∈X := by
  constructor
  · intro h
    obtain ⟨u,m,e⟩ := Finset.mem_image.mp h
    exact (move_injective g e) ▸ m
  · exact fun h => Finset.mem_image.mpr ⟨x,h,rfl⟩

theorem travel_cancel (g : Code) {X Y : Finset Key} (h : travel g X=travel g Y) : X=Y := by
  ext x
  rw [←at_key g X x,←at_key g Y x,h]

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
