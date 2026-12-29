module

public import Cyc22PaleySevenFourRemainder
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

theorem split_six (x : F) :
    x^6+7*x^4+4*x^2+10 =
      (x-1)*(x+1)*(x-3)*(x+3)*(x-4)*(x+4) := by
  have char11 : (11 : F) = 0 := by decide
  linear_combination (3*x^4-15*x^2+14)*char11

theorem roots_six (x : F) : x^6+7*x^4+4*x^2+10 = 0 ↔ x ∈ sixKeys := by
  rw [split_six]
  simp only [mul_eq_zero,← sub_neg_eq_add,sub_eq_zero,sixKeys,
    Finset.mem_insert,Finset.mem_singleton,or_assoc]

namespace Six

theorem unique (r : Six) (hc : r.sites.card = 6)
    (h₁ : r.power 1 = 0) (h₂ : r.power 2 = 8)
    (h₃ : r.power 3 = 0) (h₄ : r.power 4 = 5) : r.sites = sixKeys := by
  obtain ⟨ha,hb,hd,he⟩ := r.first_four h₁ h₂ h₃ h₄
  have hf (x : F) (hx : x ∈ r.sites) :
      x^6+7*x^4+4*x^2+(-r.e5 id)*x+r.e6 id = 0 := by
    have hz := r.vanishes id hx
    rw [via,id_eq,ha,hb,hd,he] at hz
    linear_combination hz
  obtain ⟨hu,hv⟩ := last_two hc _ _ hf
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc]; decide)
  intro x hx
  apply (roots_six x).mp
  have hz := hf x hx
  rwa [hu,hv,zero_mul,add_zero] at hz

end Six

/-- No scalar solution is promoted to a physical pair here.
The independent synthesis direction supplies that implication. -/
theorem force (q : C22ProjectiveRoot) : Force q := by
  intro r t hc ht h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := r.even_face ht (h 1 (by decide)) (h (-1) (by decide))
  exact r.unique hc h₁ h₂ h₃ h₄

theorem necessity (q : C22ProjectiveRoot) : WideLaw q := wide_of_force (force q)

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
