module

public import Cyc22DigitsLabelCentralFlatQuadBareUnique

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

theorem release_signs (hd : d ≠ 0) (ho : Outside N) (w : F) (c : Bool) :
    markedColumn c (changeKey w d (-1)) (changeKey w d 1) (changeKeys w d N) ∉
      pinsC ∪ pinsR := by
  have hb := (band_data w hd ho).1
  intro he
  rcases Finset.mem_union.mp he with hc|hr
  · obtain ⟨⟨j,u,v⟩,h₀,h₁⟩ := Finset.mem_image.mp hc
    obtain ⟨_,hu,hv,hN⟩ := marked_inj (b := j) (c := c)
      (cut_band (pin_mem.mp h₀)) hb h₁
    change u = changeKey w d (-1) at hu
    change v = changeKey w d 1 at hv
    change cutSet u v = changeKeys w d N at hN
    rw [hu,hv,← cut_move w hd (by decide : (-1 : F) ≠ 1)] at hN
    exact ho.2.2.2.1 (Finset.image_injective (change_inj w hd) hN.symm)
  obtain ⟨⟨j,u,v⟩,h₀,h₁⟩ := Finset.mem_image.mp hr
  obtain ⟨_,hv,hu,hN⟩ := marked_inj (b := j) (c := c)
    (reverse_band (cut_band (pin_mem.mp h₀))) hb h₁
  change u = changeKey w d 1 at hu
  change v = changeKey w d (-1) at hv
  change cutSet u v = changeKeys w d N at hN
  rw [hu,hv,← cut_move w hd (by decide : (1 : F) ≠ -1)] at hN
  exact ho.2.2.2.2 (Finset.image_injective (change_inj w hd) hN.symm)

theorem other_bare (hp : p ∈ bareSix q) : other p ∈ bareSix q := by
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨other_sector hm,fun he => hn ?_⟩
  change p.2ᶜ ∈ pinsC ∪ pinsR at he
  rcases Finset.mem_union.mp he with hc|hr
  · obtain ⟨⟨j,u,v⟩,h₀,h₁⟩ := Finset.mem_image.mp hc
    refine Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(!j,u,v),pin_mem.mpr (pin_mem.mp h₀),?_⟩)
    change pinC j u v = p.2ᶜ at h₁
    change pinR (!j) u v = p.2
    rw [← pinC_flip,h₁,compl_compl]
  obtain ⟨⟨j,u,v⟩,h₀,h₁⟩ := Finset.mem_image.mp hr
  refine Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨(!j,u,v),pin_mem.mpr (pin_mem.mp h₀),?_⟩)
  change pinR j u v = p.2ᶜ at h₁
  change pinC (!j) u v = p.2
  rw [← pinR_flip,h₁,compl_compl]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
