module

public import Cyc22PaleyBandEightTieDuo
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.SDiff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

variable {K H N S : Keys} {e z u v : F}

theorem Opposed.sign (d : Opposed u v) (z : F) :
    SignPair (move z (holes u v)) (move z (removeFifth v)) z (u^5) := by
  have he : SignPair (holes u v) (removeFifth v) 0 (u^5) := by
    refine ⟨by simp [holes],fifth_sign _ d.pos,?_,?_⟩
    · intro t ht
      rw [d.cover] at ht
      rw [sub_zero,(gap_mem.mp ht).1]
    · intro t ht
      rw [sub_zero,(gap_mem.mp ht).1,d.opp]
  simpa only [add_zero] using he.transport z

theorem extract_gap (he : Polarity e) (h : S ⊆ layer5 e) (hs : S.card = 4) :
    ∃ u : F, u^5 = e ∧ S = removeFifth u := by
  have hc : (layer5 e \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset h,layer5_card he,hs]
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hc
  have hi : u ∈ layer5 e \ S := by rw [hu]; exact Finset.mem_singleton_self _
  obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hi
  have hm := mem_layer5.mp ht
  refine ⟨u,hm,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro t ht
    exact gap_mem.mpr ⟨(mem_layer5.mp (h ht)).trans hm.symm,fun he => hn (he ▸ ht)⟩
  · have ha : u ≠ 0 := fun h₀ => outside he (h₀ ▸ ht)
    rw [gap_card ha,hs]

theorem extract_base (d : Tableau K H N) (e₀ : SignPair H N 0 e) :
    ∃ u v : F, Opposed u v ∧ H = holes u v ∧ N = removeFifth v := by
  have hPos : (H ∪ N)ᶜ ⊆ layer5 e := by
    intro t ht
    exact mem_layer5.mpr (by simpa using e₀.2.2.1 _ ht)
  have hNeg : N ⊆ layer5 (-e) := by
    intro t ht
    exact mem_layer5.mpr (by simpa using e₀.2.2.2 _ ht)
  obtain ⟨u,hu,hc⟩ := extract_gap e₀.2.1 hPos d.column.1
  obtain ⟨v,hv,hn⟩ := extract_gap (flip_sign e₀.2.1) hNeg d.minus
  have hp : u ≠ 0 := fun h => (sign_ne e₀.2.1).1 (by rw [← hu,h]; decide)
  have hx : Opposed u v := ⟨hp,by rw [hu,hv]⟩
  refine ⟨u,v,hx,?_,hn⟩
  calc
    H = ((H ∪ N)ᶜ ∪ N)ᶜ := (omitted d.apart).symm
    _ = _ := by rw [hc,hn,← hx.cover,omitted hx.separate]

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
