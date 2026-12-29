module

public import Cyc22SquareKeelReeds

public section

open Cyc22.Rect.Grading.Regular.Singleton.Panel.Parade.Hub.InColors.Gallery.Harbor
  renaming key_cases → slot_cases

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

private theorem meet0 : reach 0 := by unfold reach; decide +kernel
private theorem meet1 : reach 1 := by unfold reach; decide +kernel
private theorem meet2 : reach 2 := by unfold reach; decide +kernel
private theorem meet3 : reach 3 := by unfold reach; decide +kernel
private theorem meet4 : reach 4 := by unfold reach; decide +kernel
private theorem meet5 : reach 5 := by unfold reach; decide +kernel
private theorem meet6 : reach 6 := by unfold reach; decide +kernel
private theorem meet7 : reach 7 := by unfold reach; decide +kernel
private theorem meet8 : reach 8 := by unfold reach; decide +kernel
private theorem meet9 : reach 9 := by unfold reach; decide +kernel
private theorem meet10 : reach 10 := by unfold reach; decide +kernel

theorem reach_all (a : Key) : reach a := by
  rcases slot_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact meet0
  · exact meet1
  · exact meet2
  · exact meet3
  · exact meet4
  · exact meet5
  · exact meet6
  · exact meet7
  · exact meet8
  · exact meet9
  · exact meet10

theorem centered_cover {S : Finset Key} (s : S.card=4) (in0 : 0∈S) :
    ∃ i j,blown i j=S := by
  obtain ⟨a,b,c,⟨ab,bc⟩,e⟩ := sort_three (S.erase 0)
    (by rw [Finset.card_erase_of_mem in0,s])
  have a0 : a≠0 :=
    (Finset.mem_erase.mp (show a∈S.erase 0 by rw [e]; simp)).1
  obtain ⟨i,j,r⟩ := reach_all a b c a0 ab bc
  exact ⟨i,j,r.trans (by rw [←e,Finset.insert_erase in0])⟩

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
