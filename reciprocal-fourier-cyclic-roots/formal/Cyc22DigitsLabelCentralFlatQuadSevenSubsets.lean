module

public import Cyc22DigitsLabelCentralFlatQuadSevenSixth

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

theorem sum_singles (L : Keys) (g : Keys → F) :
    (∑ x ∈ L, g {x}) = ∑ Z ∈ L.powersetCard 1, g Z := by
  rw [Finset.powersetCard_one,Finset.sum_map]; rfl

/-- Fix one distinguished label. The inverse erases that label,
not an arbitrarily chosen element of the unordered pair. -/
theorem sum_at_label (L : Keys) (g : Keys → F) {x : F} (hx : x ∈ L) :
    (∑ v ∈ L.erase x, g {x,v}) =
      ∑ Z ∈ (L.powersetCard 2).filter (fun Z => x ∈ Z), g Z := by
  refine Finset.sum_bij (fun v _ => ({x,v} : Keys)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    obtain ⟨hne,hvL⟩ := Finset.mem_erase.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨?_,Finset.card_pair_eq_two_iff.mpr hne.symm⟩,Finset.mem_insert_self _ _⟩
    intro z hz
    rw [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hx
    exact hvL
  · intro v hv w _ he
    change ({x,v} : Keys) = {x,w} at he
    have hh : v ∈ ({x,w} : Keys) := by rw [← he]; simp
    rw [Finset.mem_insert,Finset.mem_singleton] at hh
    exact hh.resolve_left (Finset.mem_erase.mp hv).1
  intro Z hZ
  obtain ⟨hs,hxZ⟩ := Finset.mem_filter.mp hZ
  obtain ⟨hsu,hc⟩ := Finset.mem_powersetCard.mp hs
  have hone : (Z.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxZ,hc]
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hone
  have hmem : v ∈ Z.erase x := by rw [hv]; exact Finset.mem_singleton_self v
  obtain ⟨hn,hvZ⟩ := Finset.mem_erase.mp hmem
  refine ⟨v,Finset.mem_erase.mpr ⟨hn,hsu hvZ⟩,?_⟩
  change insert x ({v} : Keys) = Z
  rw [← hv,Finset.insert_erase hxZ]

theorem sum_pairs (L : Keys) (g : Keys → F) :
    (∑ x ∈ L, ∑ v ∈ L.erase x, g {x,v}) =
      2 * ∑ Z ∈ L.powersetCard 2, g Z := by
  calc
    _ = ∑ x ∈ L, ∑ Z ∈ L.powersetCard 2, if x ∈ Z then g Z else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [sum_at_label L g hx,Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_congr rfl fun Z hZ => ?_
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hZ
      have hh : L.filter (fun x => x ∈ Z) = Z := by
        ext x
        exact Finset.mem_filter.trans ⟨And.right,fun hx => ⟨hs hx,hx⟩⟩
      rw [← Finset.sum_filter,hh,Finset.sum_const,hc,two_smul,two_mul]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
