module

public import RFT31P17TwoPrimes
public import RFT31P17Readback
import RFT31RigidSigns
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

theorem thirteenth_power {m : ℕ} {u : ℂ} (hu : IsPrimitiveRoot u m)
    (hm : 0 < m) (hd : 13 ∣ m) : ∃ d : ℕ, IsPrimitiveRoot (u ^ d) 13 := by
  obtain ⟨d, rfl⟩ := hd
  have hd' : 0 < d := by omega
  have h := hu.pow_of_dvd hd'.ne' (dvd_mul_left d 13)
  rw [Nat.mul_div_cancel _ hd'] at h
  exact ⟨d, h⟩

/-- Pull one complex equality to the algebraic integers and reduce that equality
at both primes. No assumption is made on the 2- or 13-primary exponent of m. -/
theorem ramified {m : ℕ} {ξ ω u : ℂ}
    (hξ : IsPrimitiveRoot ξ 3) (hω : IsPrimitiveRoot ω 26)
    (hu : IsPrimitiveRoot u m) (hm : 0 < m) (hd : 13 ∣ m) :
    passes (weight ξ ω u u⁻¹) := by
  intro S z h
  obtain ⟨d, hr⟩ := thirteenth_power hu hm hd
  have e : Equations ξ ω u u⁻¹ d :=
    ⟨hξ.pow_eq_one, third_scalar hξ, RigidTrace.half_root hω, mul_inv_cancel₀ (hu.ne_zero hm.ne'),
      hr.pow_eq_one, hr.geom_sum_eq_zero (by decide)⟩
  let O := integralClosure ℤ ℂ
  let x : O := ⟨ξ, hξ.isIntegral (by decide)⟩
  let w : O := ⟨ω, hω.isIntegral (by decide)⟩
  let a : O := ⟨u, hu.isIntegral hm⟩
  let b : O := ⟨u⁻¹, hu.inv.isIntegral hm⟩
  let f := algebraMap O ℂ
  have hf : Function.Injective f := Subtype.coe_injective
  have e' : Equations x w a b d := pull_equations f hf e
  apply integral_screen e' (z := z)
  apply hf
  have h26 : f 26 = 26 := by
    change f ((26 : ℕ) : O) = ((26 : ℕ) : ℂ)
    exact map_natCast f _
  rw [map_sum, map_mul, h26, map_intCast]
  simp only [map_weight]
  exact h

theorem ramified_signed (b : Bool) {m : ℕ} {ξ ω t : ℂ}
    (hξ : IsPrimitiveRoot ξ 3) (hω : IsPrimitiveRoot ω 26)
    (ht : IsPrimitiveRoot t m) (hm : 0 < m) (hd : 13 ∣ m) : passes (power b ξ ω t) := by
  rw [power_eq b hξ hω ht hm]
  exact ramified hξ hω (parameter_root ht b) hm hd

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
