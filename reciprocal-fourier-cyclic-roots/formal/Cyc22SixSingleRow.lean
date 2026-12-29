module

public import Cyc22SixSingleBuckets
public import Cyc22SixSingleShift

/-! Read the missing row class from the signed child, without reducing the coefficients. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {M D : Finset F} {y k l : F} {C : F → ℂ} {b : ℂ}

theorem row_period (hd : PowerMask D l) (hl : l ≠ 0) (hk : k ≠ 0)
    (hm : M.card = 6) (hy : y ∈ M) (hoff : y+k ∉ M) (hc : D.card = 4)
    (ho : OldEquations q M D y k l C b) :
    b = 0 ∧ ∀ t ∈ gaps M y k, price q D l t = price q D l (-k) := by
  have he (t : F) (ht : t ∈ gaps M y k) :
      price q D l t - price q D l (-k) + b * (2*price q D l (k+t)+1) = 0 := by
    rw [← subtract_at_gap q hl hoff hc ho (gaps_missing ht),
      slope_vanishes q hd hl hk hm hy hoff hc ho, zero_mul]
  have hb : b = 0 := by
    by_contra hn
    have hp (t : F) (ht : t ∈ gaps M y k) :
        price q D l t = -1 - price q D l (-k) := by
      rcases two_prices q hd hl hk (gaps_ne hy ht) with hh | hh
      · have h := he t ht
        rw [hh, sub_self, zero_add] at h
        exact (mul_ne_zero hn (price_gap q hd hl hc (gaps_missing ht).1) h).elim
      exact hh
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (show 0 < (gaps M y k).card by rw [gaps_card hm hoff]; decide)
    apply no_fixed_shift hk (gaps_card hm hoff) (u^5) ((k+u)^5)
    · intro t ht
      exact (price_class q hd hl hc (gaps_ne hy ht) (gaps_ne hy hu)).mp
        ((hp t ht).trans (hp u hu).symm)
    intro t ht
    apply (price_class q hd hl hc (gaps_missing ht).1 (gaps_missing hu).1).mp
    have ht' := he t ht
    have hu' := he u hu
    rw [hp t ht] at ht'
    rw [hp u hu] at hu'
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      (add_right_cancel (mul_left_cancel₀ hn (add_left_cancel (ht'.trans hu'.symm))))
  refine ⟨hb, ?_⟩
  intro t ht
  have h := he t ht
  rw [hb, zero_mul, add_zero] at h
  exact sub_eq_zero.mp h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
