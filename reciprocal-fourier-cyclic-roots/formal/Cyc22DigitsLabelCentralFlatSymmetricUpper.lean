module

public import Cyc22DigitsLabelCentralFlatSymmetricMoments

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Coincidence of two edges up to reversing their endpoints. -/
abbrev sameEdge (s t a b : F) := (s = a ∧ t = b) ∨ (s = b ∧ t = a)

private theorem two_roots {s t a b : F}
    (h : offset s + offset t = offset a + offset b)
    (k : offset s * offset t = offset a * offset b) : sameEdge s t a b := by
  have hp : (offset s-offset a)*(offset s-offset b) = 0 := by
    calc
      _ = offset s ^ 2 - offset s*(offset a+offset b) + offset a*offset b := by ring
      _ = 0 := by rw [← h,← k]; ring
  rcases mul_eq_zero.mp hp with e|e
  · have he := sub_eq_zero.mp e
    rw [he] at h
    exact .inl ⟨offset_inj he,offset_inj (add_left_cancel h)⟩
  · have he := sub_eq_zero.mp e
    rw [he,add_comm (offset a) (offset b)] at h
    exact .inr ⟨offset_inj he,offset_inj (add_left_cancel h)⟩

variable {s t : F}

theorem symmetric_upper (h : Collision symmetricFour s t) :
    sameEdge s t 3 4 ∨ sameEdge s t 8 9 := by
  rcases symmetric_sum h with e|e
  · exact .inl (two_roots (e.trans (by decide)) ((symmetric_product h).trans (by decide)))
  · exact .inr (two_roots (e.trans (by decide)) ((symmetric_product h).trans (by decide)))

theorem edge_sets {a b : F} (h : sameEdge s t a b) :
    ({s,t} : Keys) = {a,b} := by
  rcases h with ⟨e,f⟩|⟨e,f⟩
  · rw [e,f]
  · rw [e,f,Finset.pair_comm]

theorem symmetric_size (h : Collision symmetricFour s t) :
    fibreAt symmetricFour s = {s,t} := by
  ext x
  rw [at_mem,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro he
    by_cases hs : x = s
    · exact .inl hs
    have hk : Collision symmetricFour s x := ⟨h.band,Ne.symm hs,he⟩
    have hn : offset s ≠ 0 := by
      intro e
      have hf := symmetric_product h
      rw [e,zero_mul] at hf
      exact (by decide : (0 : F) ≠ 2) hf
    exact .inr (offset_inj (mul_left_cancel₀ hn
      ((symmetric_product hk).trans (symmetric_product h).symm)))
  · exact fun e => e.elim (fun hx => by rw [hx]) (fun hx => hx.symm ▸ h.equal)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
