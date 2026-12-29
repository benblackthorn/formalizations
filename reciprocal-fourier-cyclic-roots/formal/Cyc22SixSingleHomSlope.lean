module

public import Cyc22SixSingleHomogeneous
public import Cyc22SixSingleBuckets

/-! Eliminate the coefficient of the unshared minority row in the homogeneous kernel. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {M D : Finset F} {y k l t : F} {C : F → ℂ} {b : ℂ}

/-- Mixed expression with twice the weighted gap wave removed. -/
@[expose] noncomputable def homSlope (q : C22ProjectiveRoot) (M D : Finset F)
    (y k l : F) (C : F → ℂ) (b : ℂ) : ℂ :=
  mix q M D y k C b l - 2*b*capWave q (l*k)

private theorem difference (hl : l ≠ 0) (ho : Homogeneous q M D y k l C b)
    (hoff : y+k ∉ M) (hd : PowerMask D l) (hc : D.card = 4) (ht : Missing M y k t) :
    homSlope q M D y k l C b * (capWave q (l*t) - capWave q (l*(-k))) =
      -b * (2*price q D l (k+t) + 1) := by
  have h₁ := homogeneous_read q hl ho ht.2
  rw [capWave_sum q ht.1, mul_zero] at h₁
  have h₂ := homogeneous_diagonal q hl ho hoff hd hc
  have hz : capWave q (l*k) * capWave q (l*(-k)) = 1 := by
    rw [← capWave_add, ← mul_add, add_neg_cancel, mul_zero, capWave_zero]
  have hw : capWave q (l*k) * capWave q (l*t) = capWave q (l*(k+t)) := by
    rw [← capWave_add, mul_add]
  calc
    _ = (mix q M D y k C b 0 + mix q M D y k C b l * capWave q (l*t)) -
        (mix q M D y k C b 0 + mix q M D y k C b l * capWave q (l*(-k))) -
        2*b*(capWave q (l*k) * capWave q (l*t)) +
        2*b*(capWave q (l*k) * capWave q (l*(-k))) := by unfold homSlope; ring
    _ = _ := by rw [h₁, h₂, hw, hz, price]; ring

theorem homogeneous_coefficients (hl : l ≠ 0) (ho : Homogeneous q M D y k l C b)
    (hoff : y+k ∉ M) (hd : PowerMask D l) (hc : D.card = 4)
    (hk : k ≠ 0) (hm : M.card = 6) :
    b = 0 ∧ mix q M D y k C b l = 0 := by
  have he := gaps_card hm hoff
  have hs : homSlope q M D y k l C b = 0 := by
    have ha : -k ∉ gaps M y k := fun h => gaps_off h rfl
    refine slope_zero q he ha hl _ (2*price q D l (-k)+1) (-b) ?_
    intro t ht
    have hg := gaps_missing ht
    rw [difference q hl ho hoff hd hc hg]
    rcases two_prices q hd hl hk hg.1 with h | h
    · exact ⟨(true,true), by rw [h]; simp [choice]⟩
    exact ⟨(true,false), by rw [h]; simp [choice]; ring⟩
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < (gaps M y k).card by omega)
  have h := difference q hl ho hoff hd hc (gaps_missing ht)
  rw [hs, zero_mul] at h
  have hb := neg_eq_zero.mp
    ((mul_eq_zero.mp h.symm).resolve_right (price_gap q hd hl hc (gaps_missing ht).1))
  exact ⟨hb, by simpa [homSlope, hb] using hs⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
