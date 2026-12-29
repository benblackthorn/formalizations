module

public import Cyc22PaleyStencilVanish
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X zero_of_two_values)

/-- At fixed t,u skip at most one bad linear site. -/
theorem linear_choice (t u : F) {E : Keys} (he : E.card = 3) :
    ∃ v ∈ E, t+u+v ≠ 0 := by
  obtain ⟨v,hv,w,hw,hn⟩ := Finset.one_lt_card.mp (show 1 < E.card by omega)
  by_cases h : t+u+v = 0
  · exact ⟨w,hw,fun e => hn (add_left_cancel (h.trans e.symm))⟩
  · exact ⟨v,hv,h⟩

private theorem h_roots {t u v w : F} (hne : v ≠ w) (hv : threeH t u v = 0)
    (hw : threeH t u w = 0) : t+u+v+w = 0 := by
  have h : (v-w)*(t+u+v+w) = 0 := by
    rw [show (v-w)*(t+u+v+w) = threeH t u v - threeH t u w by
      unfold threeH
      ring,hv,hw,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-- A quadratic cannot kill all three remaining sites. Neither zero nor
either of the normalized column holes is excluded from this row set. -/
theorem quadratic_choice (t u : F) {E : Keys} (he : E.card = 3) :
    ∃ v ∈ E, threeH t u v ≠ 0 := by
  obtain ⟨v,w,s,hvw,hvs,hws,rfl⟩ := Finset.card_eq_three.mp he
  by_contra hn
  have hv : threeH t u v = 0 := by
    by_contra h
    exact hn ⟨v,by simp,h⟩
  have hw : threeH t u w = 0 := by
    by_contra h
    exact hn ⟨w,by simp,h⟩
  have hs : threeH t u s = 0 := by
    by_contra h
    exact hn ⟨s,by simp,h⟩
  exact hws (add_left_cancel ((h_roots hvw hv hw).trans (h_roots hvs hv hs).symm))

theorem three_left {T : Keys} (hc : T.card = 5) :
    ∃ t ∈ T, ∃ u ∈ T, ∃ E : Keys, E.card = 3 ∧
      ∀ v ∈ E, v ∈ T ∧ threeVD t u v ≠ 0 := by
  obtain ⟨t,ht,u,hu,hn⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  have hk : u ∈ T.erase t := Finset.mem_erase.mpr ⟨hn.symm,hu⟩
  refine ⟨t,ht,u,hu,(T.erase t).erase u,?_,?_⟩
  · rw [Finset.card_erase_of_mem hk,Finset.card_erase_of_mem ht,hc]
  · intro v hv
    obtain ⟨hvu,hv'⟩ := Finset.mem_erase.mp hv
    obtain ⟨hvt,hv''⟩ := Finset.mem_erase.mp hv'
    exact ⟨hv'',threeVD_ne hn hvt.symm hvu.symm⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
