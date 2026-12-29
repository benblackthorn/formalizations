module

import Cyc22TwelveSingleFlip
public import Cyc22TwelveSingleSevenRoots

/-! Recover the centre first, then the overall sign at any nonexceptional physical frequency. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

theorem shifted_ne {v k : K} (h : v ≠ -k) : v+k ≠ 0 := by
  intro he
  apply h
  calc
    v = v+k-k := (add_sub_cancel_right v k).symm
    _ = -k := by rw [he,zero_sub]

theorem distinct_centre {s s' : K → ℂ} {k l : K} {a b : ℂ}
    (h : GoodSign s k a) (h' : GoodSign s' l b)
    (he : ∀ v : K, v ≠ 0 → s v = s' v) : k = l ∧ a = b := by
  have agreeAt (v : K) (hv : v ≠ 0) (hk : v ≠ -k) (hl : v ≠ -l) :
      a * chi (v+k) = b * chi (v+l) :=
    (h.2 v hv hk).symm.trans ((he v hv).trans (h'.2 v hv hl))
  have hc : k = l := by
    by_cases hab : a = b
    · apply identify_at (e := 1) one_ne_zero
      intro v hv hk hl
      rw [one_mul]
      apply mul_left_cancel₀ (sign_nonzero h.1)
      exact (agreeAt v hv hk hl).trans (by rw [hab])
    · apply identify_at (e := -1) (neg_ne_zero.mpr one_ne_zero)
      intro v hv hk hl
      rw [neg_one_mul, chi_minus]
      apply mul_left_cancel₀ (sign_nonzero h.1)
      rw [agreeAt v hv hk hl, other_pole h.1 h'.1 hab]
      ring
  subst l
  obtain ⟨v,hv⟩ := Finset.card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 8) (common_domain k k))
  have hd := (Finset.mem_sdiff.mp hv).2
  have hz : v ≠ 0 := fun e => hd (by rw [e]; simp)
  have hk : v ≠ -k := fun e => hd (by rw [e]; simp)
  exact ⟨rfl, mul_right_cancel₀ (sign_nonzero (chi_sign (shifted_ne hk))) (agreeAt v hz hk hk)⟩

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
