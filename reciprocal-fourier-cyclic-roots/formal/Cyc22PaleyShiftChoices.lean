module

public import Cyc22PaleyCrossAtom
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem shifted_linear_choice (t u d : F) {E : Keys} (he : E.card = 3) :
    ∃ v ∈ E, shiftedLinear t u v d ≠ 0 := by
  obtain ⟨v,hv,w,hw,hn⟩ := Finset.one_lt_card.mp (show 1 < E.card by omega)
  by_cases h : shiftedLinear t u v d = 0
  · refine ⟨w,hw,?_⟩
    intro ha
    apply hn
    have hr := add_right_cancel (show 2*(t+u+v)+3*d = 2*(t+u+w)+3*d from h.trans ha.symm)
    exact add_left_cancel (mul_left_cancel₀ (by decide : (2 : F) ≠ 0) hr)
  · exact ⟨v,hv,h⟩

private theorem difference_roots {t u d v w : F} (hn : v ≠ w)
    (ha : shiftedQuadratic t u v d = 0) (hb : shiftedQuadratic t u w d = 0) :
    t+u+2*d+v+w = 0 := by
  have h : (v-w)*(t+u+2*d+v+w) = 0 := by
    rw [show (v-w)*(t+u+2*d+v+w) =
      shiftedQuadratic t u v d - shiftedQuadratic t u w d by
        unfold shiftedQuadratic threeH
        ring,ha,hb,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn)

theorem shifted_quadratic_choice (t u d : F) {E : Keys} (he : E.card = 3) :
    ∃ v ∈ E, shiftedQuadratic t u v d ≠ 0 := by
  obtain ⟨v,w,z,hvw,hvz,hwz,rfl⟩ := Finset.card_eq_three.mp he
  by_contra hn
  have h (i : F) (hi : i ∈ ({v,w,z} : Keys)) : shiftedQuadratic t u i d = 0 := by
    by_contra h'
    exact hn ⟨i,hi,h'⟩
  have hv := h v (by simp)
  have hu := difference_roots hvw hv (h w (by simp))
  have hs := difference_roots hvz hv (h z (by simp))
  exact hwz (add_left_cancel (hu.trans hs.symm))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
