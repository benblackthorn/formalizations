module

public import Cyc22PaleySevenUnpull
public import Cyc22PaleySevenProjected
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

open SixField (Face Fault actual_degree)
open Legendre.Kary.Signed.C22PrimeNewton (bounded_roots)

theorem degree_five_face {P N : Keys} (hp : 0 < P.card) (h : Fault 6 1 P N) :
    Face 6 P N := by
  obtain ⟨A,B,ha,hb,he,h₁,h₂⟩ := h
  have hu : B.coeff 0 ≠ 0 := by
    intro hz
    exact he (bounded_roots hb hp (fun i _ => (constant_site hb i).trans hz))
  refine ⟨A,actual_degree ha (by decide),-B.coeff 0,neg_ne_zero.mpr hu,?_,?_⟩
  · intro i hi
    rw [← constant_site hb i]
    exact eq_neg_of_add_eq_zero_left (h₁ i hi)
  · intro i hi
    rw [neg_neg,← constant_site hb i]
    exact sub_eq_zero.mp (h₂ i hi)

theorem opposite_colour : ∀ c : Bool, ∀ x ∈ colour c, -x ∈ colour (!c) := by decide

theorem projected_keys {P N : Keys} (hp : 0 < P.card) (hn : 0 < N.card)
    (ht : (P ∪ N).card = 8) (hf : Fault 6 1 P N) :
    ∃ k c, P ⊆ unshift k (colour c) ∧ N ⊆ unshift k (colour (!c)) := by
  obtain ⟨A,ha,s,hs,he,ho⟩ := degree_five_face hp hf
  obtain ⟨k,w,hw,hA⟩ := masks_face ha hs hp hn ht he ho
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  have hg : w*(x-k)^5=s := (hA x).symm.trans (he x hx)
  have hu : x-k ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 5 ≠ 0),mul_zero] at hg
    exact hs hg.symm
  obtain ⟨c,hc⟩ := colour_cover _ hu
  refine ⟨k,c,?_,?_⟩
  · intro v hv
    have hf := hg.trans ((he v hv).symm.trans (hA v))
    exact Finset.mem_image.mpr
      ⟨v-k,colour_test c _ hc _ (mul_left_cancel₀ hw hf),sub_add_cancel _ _⟩
  · intro v hv
    have hf : w*(-(x-k))^5=w*(v-k)^5 := by
      calc
        _ = -(w*(x-k)^5) := by ring
        _ = _ := (congrArg Neg.neg hg).trans ((ho v hv).symm.trans (hA v))
    exact Finset.mem_image.mpr ⟨v-k,
      colour_test (!c) _ (opposite_colour c _ hc) _ (mul_left_cancel₀ hw hf),sub_add_cancel _ _⟩

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
