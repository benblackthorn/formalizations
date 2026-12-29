module

public import Cyc22BandEightConstantColumnsImage

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
namespace ConstantColumns

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

theorem fibre_card (p : Tag) : (fibre p).card = 10 := by
  rw [fibre,Finset.card_image_of_injective _ (fix_injective p),choices_card]

theorem fibres_disjoint {p q : Tag} (n : p ≠ q) : Disjoint (fibre p) (fibre q) := by
  refine Finset.disjoint_left.mpr ?_
  intro V hp hq
  rw [fibre,Finset.mem_image] at hp hq
  obtain ⟨N,_,e⟩ := hp
  obtain ⟨M,hm,f⟩ := hq
  exact n (tag_inverse hm (e.trans f.symm))

theorem labelled_columns : columns.card = 440 := by
  have hd : (↑(Finset.univ : Finset Tag) : Set Tag).PairwiseDisjoint fibre := by
    intro p _ q _ n
    exact fibres_disjoint n
  rw [columns, Finset.card_biUnion hd]
  simp [fibre_card]

end ConstantColumns
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

end
