module

public import Cyc22SixSingleFour
public import Cyc22SixSingleGap
public import Cyc22SixSingleGaps
public import Cyc22SixSingleSubtract

/-! Four actual missing frequencies force the physical slope to vanish. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {M D : Finset F} {y k l t : F} {C : F → ℂ} {b : ℂ}

theorem two_prices (hd : PowerMask D l) (hl : l ≠ 0) (hk : k ≠ 0)
    (ht : t ≠ 0) :
    price q D l t = price q D l (-k) ∨ price q D l t = -1-price q D l (-k) := by
  by_cases he : t^5 = (-k)^5
  · exact .inl (price_held q hd ht (neg_ne_zero.mpr hk) he)
  exact .inr (price_other q hd hl ht (neg_ne_zero.mpr hk) he)

theorem slope_vanishes (hd : PowerMask D l) (hl : l ≠ 0) (hk : k ≠ 0)
    (hm : M.card = 6) (hy : y ∈ M) (hoff : y+k ∉ M) (hc : D.card = 4)
    (ho : OldEquations q M D y k l C b) :
    slope q M D y k l C b = 0 := by
  have ha : -k ∉ gaps M y k := fun h => gaps_off h rfl
  refine slope_zero q (gaps_card hm hoff) ha hl _ (2*price q D l (-k)+1) b ?_
  intro t ht
  have hg := gaps_missing ht
  rw [subtract_at_gap q hl hoff hc ho hg]
  rcases two_prices q hd hl hk (gaps_ne hy ht) with h | h <;>
    rcases two_prices q hd hl hk hg.1 with h' | h'
  · exact ⟨(true, true), by rw [h, h']; simp [choice]⟩
  · exact ⟨(true, false), by rw [h, h']; simp [choice]; ring⟩
  · exact ⟨(false, true), by rw [h, h']; simp [choice]; ring⟩
  · exact ⟨(false, false), by rw [h, h']; simp [choice]; ring⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
