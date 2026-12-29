module

public import Cyc22SquareKeelCasting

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

theorem identifies65 (b d : Bool) : Function.Injective (write65 b d) := by
  intro u v e
  obtain ⟨a,h,k⟩ := same_address u v e
  exact Prod.ext (Subtype.ext a) (Prod.ext (Subtype.ext h)
    (ticket_pull b d u.2.2 v.2.2 k))

/-- The cells obtained from all parameters with row mode b and column mode d. -/
@[expose] def panel65 (b d : Bool) : Finset Cell := Finset.univ.image (write65 b d)

theorem panel65_card (b d : Bool) : (panel65 b d).card =
    (if b then 220 else 110)*((if d then 220 else 110)*batch b d) := by
  rw [panel65,Finset.card_image_of_injective _ (identifies65 b d),
    Finset.card_univ]
  unfold Casting
  rw [Fintype.card_prod,Fintype.card_prod,face_card,rear_card,Fintype.card_fin]

theorem different65 {b d b' d' : Bool} (h : (b,d)≠(b',d')) :
    Disjoint (panel65 b d) (panel65 b' d') := by
  refine Finset.disjoint_left.mpr ?_
  intro c u v
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp u
  obtain ⟨j,_,f⟩ := Finset.mem_image.mp v
  obtain ⟨x,y,_⟩ := same_address i j (e.trans f.symm)
  apply h
  exact Prod.ext (i.1.property.symm.trans ((congrArg rowMode x).trans j.1.property))
    (i.2.1.property.symm.trans ((congrArg highMode y).trans j.2.1.property))

theorem panel65_in {q : ℂ} (hq : IsPrimitiveRoot q 22) (b d : Bool) :
    panel65 b d ⊆ tier q 6 5 := by
  intro c h
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
  exact issued65 hq b d u

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
