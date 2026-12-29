module

public import Cyc22PaleyAdjacentInput
public import Cyc22SquareFullCounts
public import Cyc22SquareIncidence
public import Cyc22SquareSlack
public import Cyc22SquareNullity

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Exact left hand carrier of AdjFold.Input.twelve. -/
@[expose] def active (q : C22ProjectiveRoot) : Finset Masks :=
  (other q).filter fun p => 6 < majority p.1

theorem mem_active {q : C22ProjectiveRoot} {p : Masks} :
    p ∈ active q ↔
      p.1.card = 9 ∧ p.2.card = 10 ∧ Fits p ∧
      (c22OrderedFourierMinor q p.1 p.2).rank < p.1.card ∧ 6 < majority p.1 := by
  simp only [active, other, positiveSites, Finset.mem_filter, mem_shape, loss_sites]
  constructor
  · rintro ⟨⟨⟨⟨hu,hv⟩,hf,hr⟩,_⟩,hm⟩
    exact ⟨hu,hv,hf,by omega,hm⟩
  · rintro ⟨hu,hv,hf,hr,hm⟩
    exact ⟨⟨⟨⟨hu,hv⟩,hf,by omega⟩,by omega⟩,hm⟩

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
