module

public import Cyc22R3SameRootModulatedConvolution
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement (c22R2PrimeCharacter_add)

/-! The center is retained and its sign is +1. Write the centered sign word as δ₀+εχ. Fourier
inversion of the δ₀ part supplies the literal constant 1 in each convolution entry; it is not
dropped by a missing-frequency or sum-zero hypothesis. The Gaussian part has κ=−εG(1) with
χ(x−j) in the output rows. When ε²=1, the same-root Gauss square gives κ²=−11. The original full
spectral sign identity is an input. There is no construction of a rank-two plane, change of
primitive root, rank exclusion, data, or build. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

/-- Signed quadratic character with unit value restored at zero. -/
@[expose] def c22Rank20RetainedCenterSign {K : Type*} [Field K] (eps : K) (y : ZMod 11) : K :=
  (if y = 0 then 1 else 0) + eps * (c22R3QuadraticSign y : K)

theorem c22Rank20_retainedCenterSign_zero {K : Type*} [Field K] (eps : K) :
    c22Rank20RetainedCenterSign eps 0 = 1 := by
  simp [c22Rank20RetainedCenterSign,c22_r3_quadraticSign_zero]

/-- Negated signed Gauss sum for the rank-twenty Paley normalization. -/
@[expose] def c22Rank20PaleyKappa {K : Type*} [Field K] (xi eps : K) : K :=
  -(eps * c22R3Gauss xi 1)

theorem c22Rank20_paleyKappa_sq {K : Type*} [Field K] [CharZero K]
    (xi eps : K) (hxi : IsPrimitiveRoot xi 11) (hEps : eps^2 = 1) :
    (c22Rank20PaleyKappa xi eps)^2 = -(11 : K) := by
  calc
    _ = eps^2*(c22R3Gauss xi 1)^2 := by rw [c22Rank20PaleyKappa]; ring
    _ = _ := by rw [hEps,one_mul,c22_r3_gauss_square xi hxi]

theorem c22Rank20_paleyKappa_ne_zero {K : Type*} [Field K] [CharZero K]
    (xi eps : K) (hxi : IsPrimitiveRoot xi 11) (hEps : eps^2 = 1) :
    c22Rank20PaleyKappa xi eps ≠ 0 := by
  have he : eps ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hEps
    exact zero_ne_one hEps
  exact neg_ne_zero.mpr (mul_ne_zero he (c22_r3_gauss_one_ne_zero xi hxi))

private theorem c22Rank20_retainedCenter_sign_phase_sum {K : Type*} [Field K]
    (xi eps : K) (t : ZMod 11) :
    (∑ y : ZMod 11, c22Rank20RetainedCenterSign eps y * c22R2PrimeCharacter xi (t*y)) =
      1 + eps * c22R3Gauss xi t := by
  have hDelta : (∑ y : ZMod 11, (if y=0 then (1 : K) else 0) *
      c22R2PrimeCharacter xi (t*y)) = 1 := by
    calc
      _ = (if (0 : ZMod 11)=0 then (1 : K) else 0) * c22R2PrimeCharacter xi (t*0) := by
        refine Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) ?_
        intro y _ hy
        simp only [ite_eq_right hy,zero_mul]
      _ = 1 := by simp [c22R2PrimeCharacter]
  calc
    _ = (∑ y : ZMod 11, (if y=0 then (1 : K) else 0) * c22R2PrimeCharacter xi (t*y)) +
        ∑ y : ZMod 11, (eps * (c22R3QuadraticSign y : K)) * c22R2PrimeCharacter xi (t*y) := by
      simp only [c22Rank20RetainedCenterSign,add_mul,Finset.sum_add_distrib]
    _ = _ := by
      rw [hDelta,c22R3Gauss,Finset.mul_sum]
      simp only [c22R2PrimeCharacter,mul_assoc]

/-- Complex or characteristic-zero field identity at the original
time labels, once the supplied spectral sign is centered. -/
theorem c22Rank20_retainedCenter_convolution
    {K : Type*} [Field K] [CharZero K] (xi eps : K)
    (hxi : IsPrimitiveRoot xi 11) (a b : ZMod 11 → K)
    (hSign : ∀ y : ZMod 11, fourierEval xi a y =
      c22Rank20RetainedCenterSign eps y * fourierEval xi b y) (x : ZMod 11) :
    (11 : K)*a x = ∑ j : ZMod 11, b j *
      (1 + c22Rank20PaleyKappa xi eps * (c22R3QuadraticSign (x-j) : K)) := by
  let s := c22Rank20RetainedCenterSign eps
  let phase := c22R2PrimeCharacter xi
  calc
    _ = fourierEval xi (fourierEval xi a) (-x) := by
      simpa only [neg_neg] using (c22_fourierEval_positive_twice xi hxi a (-x)).symm
    _ = ∑ y : ZMod 11, (s y * (∑ j : ZMod 11, b j*phase (y*j))) * phase ((-x)*y) := by
      rw [c22_r3_fourierEval_sum_primePhase xi hxi (fourierEval xi a) (-x)]
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [hSign y,c22_r3_fourierEval_sum_primePhase xi hxi b y]
    _ = ∑ y : ZMod 11, ∑ j : ZMod 11, (s y * (b j*phase (y*j))) * phase ((-x)*y) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
    _ = ∑ j : ZMod 11, ∑ y : ZMod 11, b j * (s y * phase ((j-x)*y)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun y _ => ?_))
      have hPhase : phase ((j-x)*y) = phase (y*j) * phase ((-x)*y) := by
        rw [show (j-x)*y = y*j+(-x)*y by ring]
        exact c22R2PrimeCharacter_add hxi (y*j) ((-x)*y)
      rw [hPhase]
      ring
    _ = ∑ j : ZMod 11, b j*(1+eps*c22R3Gauss xi (j-x)) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← Finset.mul_sum]
      exact congrArg (fun z : K => b j*z) (c22Rank20_retainedCenter_sign_phase_sum xi eps (j-x))
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [c22_r3_gauss_eq_sign_mul xi (j-x),c22_r3_quadraticSign_reverse_difference,Int.cast_neg,
        c22Rank20PaleyKappa]
      ring

/-- Same primitive root and same original time x; the spectral
subtraction y−m is absorbed only by multiplying the time coordinates
by the known nonzero phase. The value at y=m has factor 1. -/
theorem c22Rank20_modulated_retainedCenter_convolution
    {K : Type*} [Field K] [CharZero K] (xi eps : K)
    (hxi : IsPrimitiveRoot xi 11) (a b : ZMod 11 → K) (m : ZMod 11)
    (hSign : ∀ y : ZMod 11, fourierEval xi a y =
      c22Rank20RetainedCenterSign eps (y-m) * fourierEval xi b y)
    (x : ZMod 11) :
    (11 : K)*c22R3ModulatedWord xi m a x =
      ∑ j : ZMod 11, c22R3ModulatedWord xi m b j *
        (1 + c22Rank20PaleyKappa xi eps * (c22R3QuadraticSign (x-j) : K)) := by
  apply c22Rank20_retainedCenter_convolution xi eps hxi
  intro y
  rw [c22_r3_modulatedWord_fourierEval xi hxi m a y,
    c22_r3_modulatedWord_fourierEval xi hxi m b y,hSign (y+m),add_sub_cancel_right]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
