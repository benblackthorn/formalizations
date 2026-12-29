module

public import RFT31B33Half

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Second component of the frequency address in family 33. -/
def darkBit33 (k : Label) : Bool := (frequency.symm k).2

/-- Selected labels on the second side of a frequency pair. -/
@[expose] def shaded33 (S : Mask) : Mask := S.filter fun k => darkBit33 k = true

/-- Family 30 slope with signs reversed on the second side. -/
@[expose] def slope33 (y : ℂ) (S : Mask) : ℂ :=
  slope30 y S - 2*slope30 y (shaded33 S)

theorem bit_power33 {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (k : Label) :
    (ω^k.val)^13 = if darkBit33 k = true then -1 else 1 := by
  obtain ⟨⟨a,l⟩,rfl⟩ := frequency.surjective k
  have h : ((ω^2)^a.val)^13=1 := by
    rw [← pow_mul, Nat.mul_comm a.val 13, pow_mul, (fourier_square hω).pow_eq_one, one_pow]
  rw [frequency_power hω, darkBit33, frequency.symm_apply_apply]
  cases l
  · exact h
  · change (-((ω^2)^a.val))^13 = -1
    linear_combination -h

/-- Odd labels alone reverse the sign of the A30 contribution.
The correction therefore uses twice the original signed slot at k. -/
theorem lag_B33 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nv : q^3*z ≠ 0) (k : Label) :
    lagAt p33B q ω z k =
      lagAt p30A q ω z k - 2*((q^3*z)-(q^3*z)⁻¹)*
        (if darkBit33 k = true then slot30 (ω^2) (frequency.symm k) else 0) := by
  rw [lag_B33_turn hω, bit_power33 hω]
  by_cases h : darkBit33 k = true
  · have nv' : q^3*(-z) ≠ 0 := by
      rw [mul_neg]
      exact neg_ne_zero.mpr nv
    rw [ite_eq_left h,ite_eq_left h,neg_one_mul,lag_A30 hq hω nv', lag_A30 hq hω nv,
      mul_neg,inv_neg]
    ring
  · rw [ite_eq_right h,ite_eq_right h,one_mul,mul_zero,sub_zero]

/-- Original signed restriction, including zero and both members of
any complete antipodal pair. A fully selected pair does not cancel. -/
theorem residual_B33 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (nv : q^3*z ≠ 0) (S : Mask) (tgt : ℤ) :
    residual p33B q ω z S tgt =
      (mass S tgt : ℂ)+((q^3*z)-(q^3*z)⁻¹)*slope33 (ω^2) S := by
  have cmp : residual p33B q ω z S tgt = residual p30A q ω z S tgt -
      2*((q^3*z)-(q^3*z)⁻¹)*slope30 (ω^2) (shaded33 S) := by
    unfold residual slope30 shaded33
    rw [sub_right_comm, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply congrArg (fun t : ℂ => t - 26*(tgt : ℂ))
    apply Finset.sum_congr rfl
    intro k _
    exact lag_B33 hq hω nv k
  rw [cmp, residual_A30 hq hω nv, slope33]
  ring

end RFT31.OriginalSix.Pilot
