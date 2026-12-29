module

public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

public section

/-! Characteristic-zero coefficient algebra for the three translates in k10 L37. Outside the
three support sites, a zero with three nonzero coefficients of sum zero forces all three integer
signs to agree. At a selected site the missing sign is zero, and a zero forces the other two
coefficients to be equal. No finite-field enumeration. -/

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

private theorem c22_r3_equal_first_signs {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p q r : ℤ) (hc : c ≠ 0) (hSum : a+b+c = 0)
    (hZero : a*(p : K)+b*(q : K)+c*(r : K) = 0) (hpq : p = q) : q = r := by
  have hProd : c*((r : K)-(q : K)) = 0 := by
    calc
      _ = (a*(p : K)+b*(q : K)+c*(r : K)) - (a+b+c)*(q : K) := by rw [hpq]; ring
      _ = 0 := by rw [hZero,hSum,zero_mul,sub_self]
  exact (Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left hc))).symm

private theorem c22_r3_two_sign_choices (p q r : ℤ)
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (hr : r = 1 ∨ r = -1)
    (hpq : p ≠ q) : p = r ∨ q = r := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      rcases hr with rfl | rfl <;> omega

/-- This is over the actual characteristic-zero coefficient field,
not a congruence on the integral reductions. -/
theorem c22_r3_three_nonzero_uniform_sign_of_zero {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p q r : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (hr : r = 1 ∨ r = -1)
    (hSum : a+b+c = 0) (hZero : a*(p : K)+b*(q : K)+c*(r : K) = 0) :
    p = q ∧ q = r := by
  by_cases hpq : p = q
  · exact ⟨hpq,c22_r3_equal_first_signs a b c p q r hc hSum hZero hpq⟩
  · exfalso
    rcases c22_r3_two_sign_choices p q r hp hq hr hpq with hpr | hqr
    · have hs : a+c+b = 0 := by simpa only [add_assoc,add_left_comm,add_comm] using hSum
      have hz : a*(p : K)+c*(r : K)+b*(q : K) = 0 := by
        simpa only [add_assoc,add_left_comm,add_comm] using hZero
      exact hpq (hpr.trans (c22_r3_equal_first_signs a c b p r q hb hs hz hpr))
    · have hs : b+c+a = 0 := by simpa only [add_assoc,add_left_comm,add_comm] using hSum
      have hz : b*(q : K)+c*(r : K)+a*(p : K) = 0 := by
        simpa only [add_assoc,add_left_comm,add_comm] using hZero
      exact hpq ((c22_r3_equal_first_signs b c a q r p ha hs hz hqr).symm.trans hqr.symm)

private theorem c22_r3_two_sign_choices_neg (p q : ℤ)
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (hpq : p ≠ q) : q = -p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

/-- At the index with coefficient a, a zero gives b=c. If the two
surviving signs were equal, the zero and the total sum would force
a=0 instead. -/
theorem c22_r3_on_site_other_coefficients_equal {K : Type*} [Field K] [CharZero K]
    (a b c : K) (p q : ℤ) (ha : a ≠ 0)
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1)
    (hSum : a+b+c = 0) (hZero : b*(p : K)+c*(q : K) = 0) : b = c := by
  have hpNe : (p : K) ≠ 0 := Int.cast_ne_zero.mpr
    (hp.elim (fun h => by rw [h]; decide) (fun h => by rw [h]; decide))
  by_cases hpq : p = q
  · have hProd : (b+c)*(p : K) = 0 := by
      calc
        _ = b*(p : K)+c*(q : K) := by rw [hpq]; ring
        _ = 0 := hZero
    have hBC : b+c = 0 := (mul_eq_zero.mp hProd).resolve_right hpNe
    exact False.elim (ha (by simpa only [add_assoc,hBC,add_zero] using hSum))
  · have hNeg : q = -p := c22_r3_two_sign_choices_neg p q hp hq hpq
    have hProd : (b-c)*(p : K) = 0 := by
      calc
        _ = b*(p : K)+c*(q : K) := by rw [hNeg,Int.cast_neg]; ring
        _ = 0 := hZero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hpNe)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
