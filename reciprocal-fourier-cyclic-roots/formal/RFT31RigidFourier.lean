module

public import RFT31RigidStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

theorem exchange (x : ℂ) (a b : ℕ) : (x ^ a) ^ b = (x ^ b) ^ a := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

theorem periodic_power {n : ℕ} {x : ℂ} (h : x ^ n = 1) (a : ℕ) :
    x ^ (a % n) = x ^ a := by
  have e := congrArg (fun m : ℕ => x ^ m) (Nat.mod_add_div a n)
  simpa only [pow_add, pow_mul, h, one_pow, mul_one] using e

theorem periodic_add {n : ℕ} [NeZero n] {x : ℂ} (h : x ^ n = 1) (i j : ZMod n) :
    x ^ (i + j).val = x ^ i.val * x ^ j.val := by
  rw [ZMod.val_add, periodic_power h, pow_add]

theorem unit_conj {n : ℕ} {x : ℂ} (h : IsPrimitiveRoot x n) (hn : n ≠ 0) :
    x * (starRingEnd ℂ) x = 1 := by
  rw [mul_comm, Complex.conj_mul', h.norm'_eq_one hn]
  simp

theorem unit_conj_power {x : ℂ} (h : x * (starRingEnd ℂ) x = 1) (m : ℕ) :
    x ^ m * (starRingEnd ℂ) (x ^ m) = 1 := by
  rw [map_pow, ← mul_pow, h, one_pow]

/-- Fourier transform of the autocorrelation sequence. -/
noncomputable abbrev fromLags (w : Word) (ξ ω : ℂ) (k : Time) : ℂ :=
  ∑ h : Time, autocorrelation w ξ h * (ω ^ k.val) ^ h.val

theorem fourier (w : Word) {ξ ω : ℂ} (hξ : IsPrimitiveRoot ξ 9)
    (hω : IsPrimitiveRoot ω 26) (k : Time) :
    energy w ξ ω k = fromLags w ξ ω k := by
  let u (j : Time) := ξ ^ (w j).val * (ω ^ k.val) ^ j.val
  have hk : (ω ^ k.val) ^ 26 = 1 := by rw [exchange ω k.val 26, hω.pow_eq_one, one_pow]
  calc
    _ = ∑ i : Time, ∑ j : Time, u j * (starRingEnd ℂ) (u i) := by
      change (∑ j, u j) * (starRingEnd ℂ) (∑ j, u j) = _
      rw [map_sum, Finset.mul_sum]
      simp only [Finset.sum_mul]
    _ = ∑ i : Time, ∑ h : Time, ξ ^ (w (i + h) - w i).val * (ω ^ k.val) ^ h.val := by
      refine Finset.sum_congr rfl ?_
      intro i _
      symm
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ ?_
      intro h
      have he : ξ ^ (w (i + h)).val = ξ ^ (w (i + h) - w i).val * ξ ^ (w i).val := by
        rw [← periodic_add hξ.pow_eq_one, sub_add_cancel]
      change _ = u (i + h) * (starRingEnd ℂ) (u i)
      dsimp only [u]
      rw [map_mul, he, periodic_add hk]
      have a := unit_conj_power (unit_conj hξ (by decide)) (w i).val
      have b := unit_conj_power (unit_conj_power (unit_conj hω (by decide)) k.val) i.val
      calc
        _ = ξ ^ (w (i + h) - w i).val * (ω ^ k.val) ^ h.val *
            (ξ ^ (w i).val * (starRingEnd ℂ) (ξ ^ (w i).val)) *
            ((ω ^ k.val) ^ i.val * (starRingEnd ℂ) ((ω ^ k.val) ^ i.val)) := by
          rw [a, b, mul_one, mul_one]
        _ = _ := by ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [fromLags, autocorrelation, Finset.sum_mul]

theorem zero_lag (w : Word) (ξ : ℂ) : autocorrelation w ξ 0 = 26 := by
  simp [autocorrelation, ZMod.card]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
