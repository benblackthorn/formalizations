module

public import Cyc22DigitsLabelCentralFlatJetCover
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {e : Bool} {p : F × F}

theorem c_apart (hp : p ∈ routings e) :
    Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin (nC e)))
      (fun i => triplesIn (cBlock e p i)) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro T hA hB
  obtain ⟨h₁,ht⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨h₂,_⟩ := Finset.mem_powersetCard.mp hB
  have he := (c_move hp i).unique (c_move hp j) (route_clean hp) ht h₁ h₂
  exact hij (c_distinct e (Finset.image_injective (change_inj p.1 (tilt_ne (routing hp))) he))

theorem r_apart (hp : p ∈ routings e) :
    Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin (nR e)))
      (fun i => triplesIn (rBlock e p i)) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro T hA hB
  obtain ⟨h₁,ht⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨h₂,_⟩ := Finset.mem_powersetCard.mp hB
  have he := (r_move hp i).unique (r_move hp j) (route_clean hp) ht h₁ h₂
  exact hij (r_distinct e (Finset.image_injective (change_inj p.1 (tilt_ne (routing hp))) he))

theorem c_size (hp : p ∈ routings e) (i : Fin (nC e)) :
    (triplesIn (cBlock e p i)).card = (cData e i).ways := by
  rw [triplesIn,Finset.card_powersetCard,cBlock,changeKeys,
    Finset.card_image_of_injective _ (change_inj p.1 (tilt_ne (routing hp))),c_ways]

theorem r_size (hp : p ∈ routings e) (i : Fin (nR e)) :
    (triplesIn (rBlock e p i)).card = (rData e i).ways := by
  rw [triplesIn,Finset.card_powersetCard,rBlock,changeKeys,
    Finset.card_image_of_injective _ (change_inj p.1 (tilt_ne (routing hp))),r_ways]

theorem c_count (hp : p ∈ routings e) : (cSheet e p).card = if e then 15 else 12 := by
  rw [cSheet,Finset.card_biUnion (c_apart hp)]
  simp only [c_size hp]
  cases e
  · change (∑ i : Fin 3, (cData false i).ways) = 12
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]; decide
  · change (∑ i : Fin 6, (cData true i).ways) = 15
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]; decide

theorem r_count (hp : p ∈ routings e) : (rSheet e p).card = if e then 3 else 18 := by
  rw [rSheet,Finset.card_biUnion (r_apart hp)]
  simp only [r_size hp]
  cases e
  · change (∑ i : Fin 15, (rData false i).ways) = 18
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]; decide
  · change (∑ i : Fin 3, (rData true i).ways) = 3
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]; decide

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
