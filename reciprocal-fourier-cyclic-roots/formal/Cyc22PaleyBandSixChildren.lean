module

public import Cyc22PaleyBandSixFibres
public import Cyc22SquareSlack
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

theorem child_gate {U V : Shore} (hp : (U,V) ∈ children) :
    U.card = 6 ∧ V.card = 6 ∧ majority V = 3 ∧ doubles V = 0 ∧
      BandVisit (U,V) ∧ ¬ BandVisit (V,U) := by
  rw [children,mem_shadowProduct,Finset.mem_biUnion,Finset.mem_image] at hp
  obtain ⟨⟨s,_,hs⟩,hr⟩ := hp
  rw [cut,Finset.mem_powersetCard] at hs
  obtain ⟨hu,h⟩ := hs
  obtain ⟨r,_,rfl⟩ := hr
  obtain ⟨hv,ha,hb⟩ := row_data r
  obtain ⟨hw,hc,_⟩ := col_data s
  have he := majority_bounds hu
  have ht := (split_numbers U).1
  have hv' := (split_numbers (rowMask r)).1
  refine ⟨h,hv,ha,hb,?_,?_⟩
  · change doubles (rowMask r) < bandMinority U ∧
      bandMinority U < bandMinority (rowMask r)
    omega
  · intro eh
    have hh : bandMinority (rowMask r) < bandMinority U := eh.2
    omega

theorem child_sub (q : C22ProjectiveRoot) : children ⊆ live q := by
  rintro ⟨U,V⟩ hp
  obtain ⟨hu,hv,_,_,he,_⟩ := child_gate hp
  rw [children,mem_shadowProduct,Finset.mem_biUnion,Finset.mem_image] at hp
  obtain ⟨⟨s,_,hs⟩,hr⟩ := hp
  rw [cut,Finset.mem_powersetCard] at hs
  obtain ⟨r,_,rfl⟩ := hr
  have h := submask_rank q (Finset.Subset.refl (rowMask r)) hs.1
  rw [c22OrderedFourierMinor_rank_swap q U (rowMask r),labelled_rank] at h
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,he,?_⟩
  rw [loss_sites]
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U (rowMask r)).rank : ℤ)
  omega

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
