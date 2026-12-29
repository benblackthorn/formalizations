module

public import Cyc22CenteredSeed
public import Cyc22CenteredStrictCut
public import Cyc22CenteredMiddle

/-! An exact physical split of the outstanding upper direction. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Upper

theorem rank_defect (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    (c22OrderedFourierMinor q p.1 p.2).rank < p.1.card := by
  rw [centered, Finset.mem_filter] at hp
  have hl := ((mem_oneSites q p).mp hp.1).2.2.1
  rw [loss_sites] at hl
  omega

theorem leading_fault (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    SixField.Fault 6 3 (keys p.2 0) (keys p.2 1) := by
  have hr := rank_defect q hp
  rw [centered, Finset.mem_filter] at hp
  obtain ⟨hs, _, _, hm, hd⟩ := (mem_oneSites q p).mp hp.1
  obtain ⟨hu, hv⟩ := mem_shape.mp hs
  have hi := key_inter p.2
  have ht := key_total p.2
  have hc := Finset.card_union_add_card_inter (keys p.2 0) (keys p.2 1)
  exact SixField.actual_fault (a := 6) (b := 3) (by omega) hm.symm (by decide) (by omega) hr

theorem upper_split (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    ((keys p.2 0).card = 5 ∧ (keys p.2 1).card = 5) ∨
    (Disjoint (keys p.1 0) (keys p.1 1) ∧
      (((keys p.2 0).card = 8 ∧ (keys p.2 1).card = 2) ∨
       ((keys p.2 1).card = 8 ∧ (keys p.2 0).card = 2))) := by
  have hr := rank_defect q hp
  have he := no_middle (leading_fault q hp)
  rw [centered, Finset.mem_filter] at hp
  obtain ⟨hs, hf, _, _, _⟩ := (mem_oneSites q p).mp hp.1
  obtain ⟨hu, hv⟩ := mem_shape.mp hs
  have hm := strict_physical q p hf hr
  have ht := key_total p.2
  have hc := key_majority p.2
  have ha := le_max_left (keys p.2 0).card (keys p.2 1).card
  have hb := le_max_right (keys p.2 0).card (keys p.2 1).card
  by_cases h : (keys p.2 0).card = 5
  · exact Or.inl ⟨h, by omega⟩
  right
  refine ⟨?_, by omega⟩
  apply Finset.disjoint_iff_inter_eq_empty.mpr
  apply Finset.card_eq_zero.mp
  rw [key_inter]
  omega

end Upper
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
