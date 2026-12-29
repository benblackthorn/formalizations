module

public import RFT31P17Template
public import RFT31RigidFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

/-- Fourier sum at the chosen time frequency. -/
noncomputable abbrev transform (a : Time → ℂ) (ω : ℂ) (k : Time) :=
  ∑ h : Time, a h * (ω ^ k.val) ^ h.val

/-- Reindex by h=j−i, with no relabelling of k. -/
theorem spectrum {ω : ℂ} (hω : ω ^ 26 = 1) (ξ u v : ℂ) (k : Time) :
    weight ξ ω u v k = transform (lag ξ u v) ω k := by
  have hk : (ω ^ k.val) ^ 26 = 1 := by
    rw [RigidTrace.exchange, hω, one_pow]
  have hi (i : Time) : (ω ^ k.val) ^ i.val * (ω ^ (26 - k.val)) ^ i.val = 1 := by
    rw [← mul_pow, ← pow_add, Nat.add_sub_of_le k.val_lt.le, hω, one_pow]
  calc
    _ = ∑ i : Time, ∑ j : Time,
        sample ξ u j * (ω ^ k.val) ^ j.val *
          (sample (ξ ^ 2) v i * (ω ^ (26 - k.val)) ^ i.val) := by
      rw [weight, amplitude, amplitude, Finset.mul_sum]
      simp only [Finset.sum_mul]
    _ = ∑ i : Time, ∑ h : Time,
        sample ξ u (i + h) * sample (ξ ^ 2) v i * (ω ^ k.val) ^ h.val := by
      refine Finset.sum_congr rfl ?_
      intro i _
      symm
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ ?_
      intro h
      change _ = sample ξ u (i + h) * (ω ^ k.val) ^ (i + h).val *
        (sample (ξ ^ 2) v i * (ω ^ (26 - k.val)) ^ i.val)
      rw [RigidTrace.periodic_add hk]
      calc
        _ = sample ξ u (i + h) * sample (ξ ^ 2) v i * (ω ^ k.val) ^ h.val *
            ((ω ^ k.val) ^ i.val * (ω ^ (26 - k.val)) ^ i.val) := by rw [hi, mul_one]
        _ = _ := by ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [transform, lag, Finset.sum_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
