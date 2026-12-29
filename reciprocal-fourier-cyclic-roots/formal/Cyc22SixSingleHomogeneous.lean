module

public import Cyc22SixSingleSignal

/-! Read a homogeneous dependence at the two actual holes. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {M D : Finset F} {y k l t : F} {C : F → ℂ} {b : ℂ}

/-- Zero coefficient on the colour row; still nine signed equations. -/
@[expose] def Homogeneous (q : C22ProjectiveRoot) (M D : Finset F)
    (y k l : F) (C : F → ℂ) (b : ℂ) : Prop :=
  ∀ w, w ≠ 0 → w ≠ l → mix q M D y k C b w = 0

private theorem sparse (hl : l ≠ 0) (ho : Homogeneous q M D y k l C b) (t : F) :
    (∑ w : F, mix q M D y k C b w * capWave q (w*t)) =
      mix q M D y k C b 0 + mix q M D y k C b l * capWave q (l*t) := by
  let f (w : F) := mix q M D y k C b w * capWave q (w*t)
  have he : (∑ w ∈ ({0,l} : Finset F), f w) = ∑ w : F, f w := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    unfold f
    rw [ho w hw.1 hw.2, zero_mul]
  rw [Finset.sum_pair hl.symm] at he
  simpa only [f, zero_mul, capWave_zero, mul_one] using he.symm

theorem homogeneous_read (hl : l ≠ 0) (ho : Homogeneous q M D y k l C b)
    (ht : ∀ r ∈ M, r-y+t ≠ 0) :
    mix q M D y k C b 0 + mix q M D y k C b l * capWave q (l*t) =
      b * (∑ w : F, capWave q (w*(k+t))) - 2*b * moment q D (k+t) := by
  have he (w : F) : mix q M D y k C b w * capWave q (w*t) =
      signal q M y C w * capWave q (w*t) + b * capWave q (w*(k+t)) -
      2*b*(digit D w * capWave q (w*(k+t))) := by
    rw [mix, mul_add, capWave_add]
    ring
  rw [← sparse q hl ho]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    signal_misses q C ht, zero_add, moment]

theorem homogeneous_diagonal (hl : l ≠ 0) (ho : Homogeneous q M D y k l C b)
    (hoff : y+k ∉ M) (hd : PowerMask D l) (hc : D.card = 4) :
    mix q M D y k C b 0 + mix q M D y k C b l * capWave q (l*(-k)) = 3*b := by
  have ht : ∀ r ∈ M, r-y+ -k ≠ 0 := by
    intro r hr
    rw [show r-y+ -k = r-(y+k) by ring]
    exact sub_ne_zero.mpr (fun h => hoff (h ▸ hr))
  have hm : moment q D 0 = 4 := by
    have h' := price_sum q hd 0
    have hn : l ∉ D := fun h => ((hd l).mp h).2 rfl
    simp only [price, mul_zero, capWave_zero, Finset.sum_const,
      Finset.card_insert_of_notMem hn, hc] at h'
    have he : moment q D 0 + 1 = (4 : ℂ) + 1 := by
      rw [h']
      norm_num
    exact add_right_cancel he
  rw [homogeneous_read q hl ho ht, add_neg_cancel, full_diagonal, hm]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
