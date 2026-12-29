module

public import Cyc22PaleyEightNoSpareFourRestriction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

theorem left_size : leftSet.card = 4 := by decide
theorem right_size : rightSet.card = 4 := by decide
theorem apart : Disjoint leftSet rightSet := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  decide

theorem absent_keys : missing leftSet rightSet = absent := by
  have sub : absent ⊆ missing leftSet rightSet := by
    intro x h
    rw [missing,Finset.mem_compl]
    simp only [absent,AdjFold.TwoDouble.Seed.less,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide
  symm
  apply Finset.eq_of_subset_of_card_le sub
  rw [missing,Finset.card_compl,ZMod.card,
    Finset.card_union_of_disjoint apart,left_size,right_size]
  decide

theorem mark_inside {r : F} (hr : r ≠ 0) :
    marks r ⊆ (holes r)ᶜ := by
  intro x hx
  rw [Finset.mem_compl,hole_poly]
  have a : x^2 = r^2 := by
    simp only [marks,BandEight.SevenSix.dyad,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> ring
  rw [show x^4=(x^2)^2 by ring,a,show (r^2)^2-r^2*r^2+5*r^4 = 5*r^4 by ring]
  exact mul_ne_zero (by decide : (5:F) ≠ 0) (pow_ne_zero _ hr)

theorem radius_mass {r : F} (hr : r ≠ 0) :
    (marks r).card = 2 ∧ (holes r).card = 4 ∧ tot (holes r) = 0 := by
  let A : Keys := {1,-1}
  let B : Keys := {3,-3,5,-5}
  have j : Function.Injective (fun x : F => x*r) := by
    intro x y e
    exact mul_right_cancel₀ hr e
  have e : marks r = A.image (fun x => x*r) := by
    simp only [A,marks,BandEight.SevenSix.dyad,Finset.image_insert,Finset.image_singleton,
        one_mul,neg_mul]
  have f : holes r = B.image (fun x => x*r) := by
    simp only [B,holes,Finset.image_insert,Finset.image_singleton,neg_mul]
  rw [e,f,Finset.card_image_of_injective _ j,Finset.card_image_of_injective _ j]
  refine ⟨by decide,by decide,?_⟩
  rw [tot,CentralFold.QuadJets.Seven.Low.total,Finset.sum_image j.injOn,← Finset.sum_mul,
    show (∑ x ∈ B, x) = 0 by decide,zero_mul]

theorem literal_normal {r : F} (hr : r ≠ 0) :
    Normal leftSet rightSet (holes r)ᶜ (marks r) := by
  obtain ⟨a,b,c⟩ := radius_mass hr
  refine ⟨⟨left_size,right_size,apart,?_,a⟩,?_,?_,Or.inr ?_⟩
  · rw [Finset.card_compl,ZMod.card,b]
  · rw [absent_keys]; decide
  · rwa [compl_compl]
  decide

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
