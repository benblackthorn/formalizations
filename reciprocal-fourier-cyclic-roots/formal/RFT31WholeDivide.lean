module

public import RFT31PrimitiveThird

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

theorem integral_prime {u : ℂ} {m q : ℕ} (hq : q.Prime)
    (hu : IsIntegral ℤ u) (he : (m : ℂ) = q * u) : q ∣ m := by
  let E : Subfield ℂ := ⊤
  let a : integers E := ⟨u,show u ∈ E from trivial,hu⟩
  have hs : silent q ((q : integers E) * a) := by
    intro I _ hI
    exact I.mul_mem_right a hI
  apply natural_silence hq hs
  change (integers E).subtype ((q : integers E)*a) = _
  rw [map_mul,map_natCast,he]
 ; rfl

theorem integral_square {u : ℂ} {m : ℕ} (hu : IsIntegral ℤ u)
    (he : (m : ℂ) = 25 * u) : 25 ∣ m := by
  have h5 : Nat.Prime 5 := by decide
  have hi : IsIntegral ℤ ((5 : ℂ) * u) := by
    have h : IsIntegral ℤ (5 : ℂ) := by
      simpa only [Nat.cast_ofNat] using (isIntegral_natCast (R := ℤ) (B := ℂ) 5)
    exact h.mul hu
  have hd := integral_prime (m := m) h5 hi
    (by rw [he,Nat.cast_ofNat]; ring)
  obtain ⟨b,hb⟩ := hd
  have h : (b : ℂ) = ((5 : ℕ) : ℂ) * u := by
    rw [hb,Nat.cast_mul,Nat.cast_ofNat] at he
    apply mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0)
    rw [he,Nat.cast_ofNat]
    ring
  obtain ⟨a,ha⟩ := integral_prime h5 hu h
  exact ⟨a,by rw [hb,ha,← Nat.mul_assoc]⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
