module

public import Cyc22RankTwentyW1ModTwoDiagonalRemoval
public import Cyc22RankTwentySingletonPrimeFourier

public section

/-! The characteristic-zero normalized one-hole convolution. The modes are already in the exact
absent/shared chart 0/1. The shared output contributes its own free scalar, which cancels from
row differences only after multiplication by the physical row phase. No w0 Paley/retained-center
or mod-two argument is used here. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22CanonicalElevenNonzero

private theorem c22_rankTwenty_w1_inverse_exponent_kernel {K : Type*} [Field K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (j x y : ZMod 11) :
    ξ ^ (y.val*j.val) * (ξ⁻¹) ^ (x.val*y.val) = ξ ^ ((j-x)*y).val := by
  have hPos : ξ ^ (y.val*j.val) = c22R2PrimeCharacter ξ (j*y) := by
    unfold c22R2PrimeCharacter
    rw [Nat.mul_comm y.val j.val, ZMod.val_mul]
    simpa only [hξ.eq_orderOf] using (pow_mod_orderOf ξ (j.val*y.val)).symm
  rw [hPos, c22R2_inversePower_eq_negativeCharacter hξ, ← c22R2PrimeCharacter_add hξ]
  have h : j*y + -(x*y) = (j-x)*y := by ring
  rw [h]; rfl

private def c22_w1_rowDelta {K : Type*} [Field K] (j : ZMod 11) (x : ZMod 11) : K :=
  if x = j then 1 else 0

private theorem c22_w1_rowDelta_fourier {K : Type*} [Field K] (ξ : K) (j y : ZMod 11) :
    fourierEval ξ (c22_w1_rowDelta j) y = ξ ^ (y.val*j.val) := by
  rw [c22_rank20_singleton_primeFourier_apply ξ (c22_w1_rowDelta j) j
    (fun z hz => by simp only [c22_w1_rowDelta, ite_eq_right hz]) y]
  simp only [c22_w1_rowDelta, ite_true, one_mul]

/-- In the normalized chart one input difference of point masses gives
a constant across the rows where the lifted large word vanishes. -/
theorem c22_rankTwenty_w1_normalized_row_at_omitted_input
    {K : Type*} [Field K] {ξ : K} (hξ : IsPrimitiveRoot ξ 11)
    (T : Finset (ZMod 11)) (a b : ZMod 11 → K) (τ : K) (j k x : ZMod 11)
    (hb : ∀ y, b y = (if y = j then 1 else 0) - (if y = k then 1 else 0))
    (hLift : ∀ y, fourierEval ξ a y =
      (if y ∈ T then (-1 : K) else 1) * fourierEval ξ b y + (if y = 1 then τ else 0))
    (hOff : a x = 0) :
    c22RankTwentyW1IntegralRow ξ T x j - c22RankTwentyW1IntegralRow ξ T x k + τ = 0 := by
  classical
  have hbWord : b = fun y => c22_w1_rowDelta j y - c22_w1_rowDelta k y := funext hb
  have hB (y : ZMod 11) : fourierEval ξ b y = ξ ^ (y.val*j.val) - ξ ^ (y.val*k.val) := by
    rw [hbWord]
    calc
      _ = fourierEval ξ (c22_w1_rowDelta j) y - fourierEval ξ (c22_w1_rowDelta k) y := by
        simp only [fourierEval, sub_mul, Finset.sum_sub_distrib]
      _ = _ := by simp only [c22_w1_rowDelta_fourier]
  have hOneVal : (1 : ZMod 11).val = 1 := by decide
  have hCorrection :
      (∑ y : ZMod 11, (if y = 1 then τ else 0) * (ξ⁻¹) ^ (x.val*y.val)) = τ * (ξ⁻¹)^x.val := by
    calc
      _ = (if (1 : ZMod 11) = 1 then τ else 0) * (ξ⁻¹) ^ (x.val*(1 : ZMod 11).val) := by
        refine Finset.sum_eq_single_of_mem 1 (Finset.mem_univ 1) ?_
        intro y _ hy
        simp only [ite_eq_right hy, zero_mul]
      _ = _ := by simp only [ite_true, hOneVal, mul_one]
  have hInv : (11 : K) * a x =
      c22RankTwentyW1IntegralSignedSum ξ T (j-x) -
        c22RankTwentyW1IntegralSignedSum ξ T (k-x) + τ * (ξ⁻¹)^x.val := by
    calc
      _ = fourierEval (ξ⁻¹) (fourierEval ξ a) x :=
        (c22PrimeEleven_fourierEval_inverse_comp_apply hξ a x).symm
      _ = ∑ y : ZMod 11, fourierEval ξ a y * (ξ⁻¹) ^ (x.val*y.val) := rfl
      _ = ∑ y : ZMod 11,
          (((if y ∈ T then (-1 : K) else 1) * ξ ^ ((j-x)*y).val -
            (if y ∈ T then (-1 : K) else 1) * ξ ^ ((k-x)*y).val) +
              (if y = 1 then τ else 0) * (ξ⁻¹) ^ (x.val*y.val)) := by
        refine Finset.sum_congr rfl ?_
        intro y _
        calc
          _ = ((if y ∈ T then (-1 : K) else 1) * (ξ ^ (y.val*j.val) * (ξ⁻¹) ^ (x.val*y.val)) -
                (if y ∈ T then (-1 : K) else 1) * (ξ ^ (y.val*k.val) * (ξ⁻¹) ^ (x.val*y.val))) +
                  (if y = 1 then τ else 0) * (ξ⁻¹) ^ (x.val*y.val) := by
            rw [hLift y, hB y]; ring
          _ = _ := by rw [c22_rankTwenty_w1_inverse_exponent_kernel hξ j x y,
            c22_rankTwenty_w1_inverse_exponent_kernel hξ k x y]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hCorrection]; rfl
  have hZero : c22RankTwentyW1IntegralSignedSum ξ T (j-x) -
      c22RankTwentyW1IntegralSignedSum ξ T (k-x) + τ * (ξ⁻¹)^x.val = 0 := by
    simpa only [hOff, mul_zero] using hInv.symm
  have hPower : ξ ^ x.val * (ξ⁻¹)^x.val = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (hξ.ne_zero (by decide)))]
  calc
    _ = ξ ^ x.val * (c22RankTwentyW1IntegralSignedSum ξ T (j-x) -
          c22RankTwentyW1IntegralSignedSum ξ T (k-x)) +
          τ * (ξ ^ x.val * (ξ⁻¹)^x.val) := by
      rw [hPower, mul_one, mul_sub]; rfl
    _ = ξ ^ x.val * (c22RankTwentyW1IntegralSignedSum ξ T (j-x) -
          c22RankTwentyW1IntegralSignedSum ξ T (k-x) + τ * (ξ⁻¹)^x.val) := by ring
    _ = _ := by rw [hZero, mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
