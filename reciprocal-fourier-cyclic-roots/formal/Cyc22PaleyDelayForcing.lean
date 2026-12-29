module

public import Cyc22PaleyDelayFactors

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {P N T : Keys} {t u v c d : F}

theorem gap_first (h : GapOrders P N T c d) (hd : d ≠ 0) (ht : t ∈ T) (hu : u ∈ T)
    (hv : v ∈ T) (hs : threeVD t u v ≠ 0) : signSum P N (gapBlock c 0) = 0 := by
  have he := h t ht u hu v hv 4
  rw [gap_form_four,signSum_mul] at he
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide : (-12 : F) ≠ 0) hd) hs)

theorem gap_second (h : GapOrders P N T c d) (hd : d ≠ 0) (ht : t ∈ T) (hu : u ∈ T)
    (hv : v ∈ T) (hs : threeVD t u v ≠ 0) (hl : shiftedLinear t u v d ≠ 0)
    (h₀ : signSum P N (gapBlock c 0) = 0) : signSum P N (gapBlock c 1) = 0 := by
  have he := h t ht u hu v hv 5
  simp only [gap_form_five,signSum_mul,signSum_add,h₀,mul_zero,add_zero] at he
  have hk := (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide : (-10 : F) ≠ 0) hd) hs)
  exact (mul_eq_zero.mp hk).resolve_left hl

theorem gap_third (h : GapOrders P N T c d) (hd : d ≠ 0) (ht : t ∈ T) (hu : u ∈ T)
    (hv : v ∈ T) (hs : threeVD t u v ≠ 0) (hl : shiftedQuadratic t u v d ≠ 0)
    (h₀ : signSum P N (gapBlock c 0) = 0) (h₁ : signSum P N (gapBlock c 1) = 0) :
    signSum P N (gapBlock c 2) = 0 := by
  have he := h t ht u hu v hv 6
  simp only [gap_form_six,signSum_mul,signSum_add,h₀,h₁,mul_zero,add_zero] at he
  have hk := (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide : (-30 : F) ≠ 0) hd) hs)
  exact (mul_eq_zero.mp hk).resolve_left hl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
