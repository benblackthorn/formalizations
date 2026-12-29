module

public import Cyc22SquareKeelLaws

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

theorem move_compl (g : Code) (X : Finset Key) :
    travel g Xᶜ=(travel g X)ᶜ := by
  ext t
  obtain ⟨x,rfl⟩ := full_move g t
  rw [at_key,Finset.mem_compl,Finset.mem_compl,at_key]

theorem move_meet (g : Code) (X Y : Finset Key) :
    travel g (X∩Y)=travel g X∩travel g Y := by
  ext t
  obtain ⟨x,rfl⟩ := full_move g t
  rw [at_key,Finset.mem_inter,Finset.mem_inter,at_key,at_key]

theorem move_union (g : Code) (X Y : Finset Key) :
    travel g (X∪Y)=travel g X∪travel g Y := by
  unfold travel
  rw [Finset.image_union]

theorem back_image (g : Code) (X : Finset Key) :
    ∃ S, travel g S=X := by
  let S := Finset.univ.filter (fun i => moveKey g i∈X)
  refine ⟨S,?_⟩
  ext t
  obtain ⟨x,rfl⟩ := full_move g t
  simp only [at_key,S,Finset.mem_filter,Finset.mem_univ,true_and]

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
