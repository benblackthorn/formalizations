module

public import RFT31CubePrice
public import RFT31AmplitudeFrequency

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

open Diagonal

theorem price_of_letters (hb : fixedOrder B 3) (f : ZMod n → ℤ) :
    ∃ a b : ℤ, mass (∑ j, (f j : ℂ) * B j) = (price a b : ℂ) := by
  obtain ⟨u,hu⟩ : ∃ u : ℂ, IsPrimitiveRoot u 3 :=
    ⟨_,Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  have hs (s : Finset (ZMod n)) : shape u 1 (∑ j ∈ s, (f j : ℂ)*B j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,0,by simp⟩
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact plus_shape (cubic_shape hu one_ne_zero
        (show B j ^ 3 = (1 : ℂ)^3 by rw [hb.2 j,one_pow]) (f j)) ih
  obtain ⟨a,b,h⟩ := hs Finset.univ
  exact ⟨a,b,by rw [h,mul_one,mass_price hu]⟩

theorem price_nat (hb : fixedOrder B 3) (f : ZMod n → ℤ) :
    ∃ a : ℕ, mass (∑ j, (f j : ℂ) * B j) = (a : ℂ) := by
  obtain ⟨a,b,h⟩ := price_of_letters hb f
  refine ⟨(price a b).toNat,?_⟩
  rw [h,← Int.cast_natCast,Int.toNat_of_nonneg (price_nonneg a b)]

theorem middle_price (hω : IsPrimitiveRoot ω n) (hn : n = n/2*2)
    (hb : fixedOrder B 3) :
    ∃ a b : ℤ, profile ω B (middle n) = (price a b : ℂ) := by
  rw [middle_value hω hn (fixed_torsion hb)]
  simpa only [alternating, Int.cast_pow, Int.cast_neg, Int.cast_one] using
    price_of_letters hb (fun j => (-1 : ℤ) ^ j.val)

/-- 5 is inert; the full quadratic form is needed, not just a trace. -/
theorem five_inert {a b : ℤ} (h : 5 ∣ price a b) : 25 ∣ price a b := by
  have hz : ((price a b : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  simp only [price,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow] at hz
  have h5 : ∀ x y : ZMod 5, x^2-x*y+y^2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha,hb⟩ := h5 _ _ hz
  obtain ⟨a',rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  obtain ⟨b',rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  exact ⟨price a' b',by norm_num [price]; ring⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
