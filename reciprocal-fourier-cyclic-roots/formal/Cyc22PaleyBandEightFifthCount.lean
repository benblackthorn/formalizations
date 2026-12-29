module

public import Cyc22PaleyBandEightFifthSkewNames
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

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

private theorem image_count {ι α : Type} [Fintype ι] [DecidableEq α]
    (S : Finset α) (f : ι → α)
    (onto : ∀ {x}, x ∈ S → ∃ i, f i = x) (inside : ∀ i, f i ∈ S)
    (inj : Function.Injective f) : S.card = Fintype.card ι := by
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ inj]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := onto hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact inside i

theorem centered_count (q : C22ProjectiveRoot) : (centered q).card = 24200 := by
  exact (image_count (centered q) inclinedMask inclined_onto
    (inclined_mem q) (inclined_inj q)).trans inclined_count

/-- Ordered (7,5) positives at the given physical root. No contact
predicate is transposed, and no historical input fixes a population. -/
theorem seven_five (q : C22ProjectiveRoot) :
    ((positiveSites q 8 8).filter fun T =>
      majority T.1 = 7 ∧ majority T.2 = 5).card = 121000 := by
  change (direct q).card = _
  rw [split_direct q,centered_count q]

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
