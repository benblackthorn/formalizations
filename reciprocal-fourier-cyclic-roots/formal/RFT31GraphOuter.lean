module

public import RFT31GraphBands
import Mathlib.Data.Finset.Max

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

/-- The extremes must be taken among nonzero coefficients at this frequency. -/
theorem unique_active {F : ℤ → ℂ} {S : Finset ℤ}
    (hs : ∀ t, F t ≠ 0 → t ∈ S)
    (hc : ∀ r : ℤ, r ≠ 0 → (∑ t ∈ S, F (t + r) * (starRingEnd ℂ) (F t)) = 0)
    {a b : ℤ} (ha : F a ≠ 0) (hb : F b ≠ 0) : a = b := by
  classical
  by_contra hab
  let A := S.filter fun t => F t ≠ 0
  have hm (t : ℤ) : t ∈ A ↔ F t ≠ 0 :=
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hs t h, h⟩⟩
  have hne : A.Nonempty := ⟨a, (hm a).mpr ha⟩
  let i := A.min' hne
  let j := A.max' hne
  have hi : F i ≠ 0 := (hm i).mp (A.min'_mem hne)
  have hj : F j ≠ 0 := (hm j).mp (A.max'_mem hne)
  have small (t : ℤ) (ht : F t ≠ 0) : i ≤ t := A.min'_le t ((hm t).mpr ht)
  have large (t : ℤ) (ht : F t ≠ 0) : t ≤ j := A.le_max' t ((hm t).mpr ht)
  have hr : j - i ≠ 0 := by
    have a₁ := small a ha
    have a₂ := large a ha
    have b₁ := small b hb
    have b₂ := large b hb
    omega
  have hv : (∑ t ∈ S, F (t + (j - i)) * (starRingEnd ℂ) (F t)) =
      F j * (starRingEnd ℂ) (F i) := by
    rw [Finset.sum_eq_single i]
    · rw [show i + (j - i) = j by omega]
    · intro t _ hti
      by_cases ht : F t = 0
      · rw [ht, map_zero, mul_zero]
      have hh : F (t + (j - i)) = 0 := by
        by_contra hn
        have hl := small t ht
        have hu := large _ hn
        omega
      rw [hh, zero_mul]
    · intro h
      exact False.elim (h (hs i hi))
  have hstar : (starRingEnd ℂ) (F i) ≠ 0 := by
    intro h
    exact hi ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  exact mul_ne_zero hj hstar (hv.symm.trans (hc _ hr))

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
