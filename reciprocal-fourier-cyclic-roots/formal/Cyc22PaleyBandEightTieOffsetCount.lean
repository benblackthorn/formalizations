module

public import Cyc22PaleyBandEightTieRange
import Mathlib.Data.Finset.Card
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

attribute [local irreducible] notCentered levelFamily crossFamily centerPart

theorem not_centered_sub (q : C22ProjectiveRoot) : notCentered ⊆ tied q := by
  intro T ht
  obtain ⟨y,b,K,H,N,rfl,d,g,_⟩ := (offset_range q).mp ht
  exact d.realize g y b

theorem center_range {q : C22ProjectiveRoot} {T : Masks} :
    T ∈ centerPart q ↔ ∃ y b K H N, T = labels y b false K H N ∧
      Tableau K H N ∧ Circuit q K H N ∧ (∑ k ∈ K, k) = 0 := by
  rw [centerPart,Finset.mem_sdiff,tie_iff,offset_range q]
  constructor
  · rintro ⟨⟨y,b,K,H,N,he,d,g⟩,hn⟩
    refine ⟨y,b,K,H,N,he,d,g,?_⟩
    by_contra h
    exact hn ⟨y,b,K,H,N,he,d,g,h⟩
  · rintro ⟨y,b,K,H,N,he,d,g,hz⟩
    refine ⟨⟨y,b,K,H,N,he,d,g⟩,?_⟩
    rintro ⟨x,c,L,I,J,hf,t,_,hl⟩
    have hk := (tie_inj d t (he.symm.trans hf)).2.2.1
    exact hl (hk ▸ hz)

theorem offset_total : notCentered.card = 121000+24200 := by
  rw [notCentered,Finset.card_union_of_disjoint separate_families,level_card,cross_card]

/-- The remaining term uses the exact zero-sum predicate above.
There is no transpose or contact adjustment in these two positive counts. -/
theorem tie_split (q : C22ProjectiveRoot) :
    (tied q).card = (121000+24200) + (centerPart q).card := by
  rw [← offset_total,centerPart,add_comm]
  exact (Finset.card_sdiff_add_card_eq_card (not_centered_sub q)).symm

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
