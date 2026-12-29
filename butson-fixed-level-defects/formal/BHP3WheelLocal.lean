module

public import BHP3WheelGeneric
public import BHP3WheelSpecial
public import BHP3WheelScalar
public import BHP3SpectralSplit

public section

/- One nontrivial fifth root. The matrices are 2B before scaling,
and the second has parameter t³ because 3 is inverse to 2 mod 5. -/
namespace BHP3Rect.Wheel
open Spectrum BHP3Minor.Lift

variable {K : Type*} [Field K] [CharZero K] {t : K}

theorem two_tests (ht : t^5 = 1) (hne : t ≠ 1) (kind : Bool) :
    pivot (triple kind t) ≠ 0 ∧
    delta (triple kind t) (triple kind (t^3)) ≠ 0 := by
  have h8 : (8 : K) ≠ 0 := by
    have h : ((8 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    simpa only [Nat.cast_ofNat] using h
  have h10 : (10 : K) ≠ 0 := by
    have h : ((10 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    simpa only [Nat.cast_ofNat] using h
  have hn : t ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 5 ≠ 0)] at ht
    exact zero_ne_one ht
  have hp := sub_ne_zero.mpr hne
  have hm := sub_ne_zero.mpr (Ne.symm hne)
  cases kind
  · change pivot (Gauss.genericBlock t) ≠ 0 ∧
      delta (Gauss.genericBlock t) (Gauss.genericBlock (t^3)) ≠ 0
    rw [(seeds ht).1, generic_delta ht]
    exact ⟨mul_ne_zero h8 hm,mul_ne_zero (mul_ne_zero h10 hn) hp⟩
  · change pivot (Gauss.specialBlock t) ≠ 0 ∧
      delta (Gauss.specialBlock t) (Gauss.specialBlock (t^3)) ≠ 0
    rw [(seeds ht).2, special_delta ht]
    exact ⟨mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 3 hn)) hp,mul_ne_zero h10 hm⟩

theorem local_pair (ht : t^5 = 1) (hne : t ≠ 1) (kind : Bool)
    {h : K} (hh : 2*h = 1) (T : Raw K) :
    (h • triple kind t)*T = T*(h • triple kind t) ∧
    (h • triple kind (t^3))*T = T*(h • triple kind (t^3)) ↔
      ∃ c : K, T = c • (1 : Raw K) := by
  have hs : h ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hh
    exact zero_ne_one hh
  rw [scale_iff hs, scale_iff hs]
  have k := two_tests ht hne kind
  exact only_scalars k.1 k.2 T

end BHP3Rect.Wheel
