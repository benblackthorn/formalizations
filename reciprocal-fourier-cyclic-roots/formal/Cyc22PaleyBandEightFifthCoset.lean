module

public import Cyc22PaleyBandEightFifthTransport
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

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

/-- Sign condition on the fifth-power level. -/
abbrev Polarity :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.IsSign

/-- Residues whose fifth power equals the specified value. -/
@[expose] def layer5 (e : F) : Keys := Finset.univ.filter fun t : F => t^5 = e

variable {t e : F}

theorem mem_layer5 : t ∈ layer5 e ↔ t^5 = e := by simp [layer5]

theorem flip_sign (he : Polarity e) : Polarity (-e) := by
  rcases he with rfl|rfl
  · exact .inr rfl
  · exact .inl (neg_neg _)

theorem sign_ne (he : Polarity e) : e ≠ 0 ∧ e ≠ -e := by
  rcases he with rfl|rfl <;> decide

theorem outside (he : Polarity e) : 0 ∉ layer5 e := by
  rw [mem_layer5,zero_pow (by decide : 5 ≠ 0)]
  exact (sign_ne he).1.symm

theorem signed_apart (he : Polarity e) : Disjoint (layer5 e) (layer5 (-e)) :=
  Finset.disjoint_left.mpr fun _ hu hv =>
    (sign_ne he).2 ((mem_layer5.mp hu).symm.trans (mem_layer5.mp hv))

theorem partition5 (he : Polarity e) :
    layer5 e ∪ layer5 (-e) = Finset.univ.erase 0 := by
  ext x
  rw [Finset.mem_union,mem_layer5,mem_layer5,Finset.mem_erase,
    and_iff_left (Finset.mem_univ x)]
  constructor
  · rintro (h|h) rfl
    · exact outside he (mem_layer5.mpr h)
    · exact outside (flip_sign he) (mem_layer5.mpr h)
  · intro hx
    rcases he with rfl|rfl
    · exact fifth_sign _ hx
    · rw [neg_neg]
      exact (fifth_sign _ hx).symm

theorem negative_image (e : F) :
    (layer5 e).image Neg.neg = layer5 (-e) := by
  ext x
  rw [Finset.mem_image,mem_layer5]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [← mem_layer5.mp ht]
    ring
  · intro hx
    refine ⟨-x,mem_layer5.mpr ?_,neg_neg _⟩
    rw [show (-x)^5 = -(x^5) by ring,hx,neg_neg]

theorem layer5_card (he : Polarity e) : (layer5 e).card = 5 := by
  have hc := congrArg Finset.card (partition5 he)
  rw [Finset.card_union_of_disjoint (signed_apart he),← negative_image e,
    Finset.card_image_of_injective _ neg_injective,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card] at hc
  omega

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
