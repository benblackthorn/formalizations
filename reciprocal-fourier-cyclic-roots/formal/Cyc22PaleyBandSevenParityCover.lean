module

public import Cyc22PaleyBandSevenParityCode
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

theorem exact_cover : Finset.univ.image code = (Finset.univ : Keys).powersetCard 4 := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,code_size x⟩
  · rw [Finset.card_powersetCard,Finset.card_image_of_injective _ code_inj,
      Finset.card_univ,Finset.card_univ,ZMod.card,code_card]
    decide

theorem every_frame {S : Keys} (hs : S.card = 4) :
    ∃ (t : Kind) (b a : F) (ha : a ≠ 0), S = (t.frame.move b a ha).points := by
  have hm : S ∈ (Finset.univ : Keys).powersetCard 4 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩
  rw [← exact_cover] at hm
  obtain ⟨⟨k,u⟩,_,rfl⟩ := Finset.mem_image.mp hm
  rcases u with ⟨b,i⟩|⟨b,i⟩
  · exact ⟨symKind b,k-fourRay i*centre (symKind b).frame.points,
      fourRay i,four_ray_ne i,rfl⟩
  · exact ⟨skewKind b,k-SixField.step i*centre (skewKind b).frame.points,
      SixField.step i,SixField.step_ne i,rfl⟩

/-- The opposite four frequencies can be centered by just one translate,
without a second choice of primitive character. -/
theorem centered_panel {S : Keys} (hs : S.card = 4) :
    ∃ (p : Panel) (c : F), p.total = 0 ∧ S = (p.move c 1 one_ne_zero).points := by
  obtain ⟨u,rfl⟩ := panel_of_card hs
  let c := centre u.points
  refine ⟨u.move (-c) 1 one_ne_zero,c,?_,?_⟩
  · rw [Panel.total_move]
    unfold c
    rw [Panel.centre]
    calc
      _ = -(11 : F) * u.total := by ring
      _ = _ := by rw [show (11 : F) = 0 by decide,neg_zero,zero_mul]
  · rw [Panel.move_move,Panel.points_move]
    simp

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
