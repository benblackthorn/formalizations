module

public import Cyc22PaleyBandEightHighExhaust
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

private theorem full_image {ι α : Type} [Fintype ι] [DecidableEq α]
    (S : Finset α) (f : ι → α)
    (onto : ∀ {x}, x ∈ S → ∃ i, f i = x) (inside : ∀ i, f i ∈ S) :
    S = Finset.univ.image f := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := onto hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact inside i

theorem all_original (q : C22ProjectiveRoot) :
    sector q = Finset.univ.image physical :=
  full_image (sector q) physical physical_onto (physical_mem q)

/-- An ordered population, not a claim about its contact profile. -/
theorem seven_six (q : C22ProjectiveRoot) :
    ((positiveSites q 8 8).filter fun T =>
      majority T.1 = 7 ∧ majority T.2 = 6).card = 121000 := by
  change (sector q).card = _
  rw [all_original q,Finset.card_image_of_injective _ physical_inj,
    Finset.card_univ,parameter_card]

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
