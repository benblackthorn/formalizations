module

public import Cyc22R3ZeroOverlapQuadraticSignMoments
public import Cyc22ActualSameRootTwoDirectionDichotomy

public section

/-! Characteristic-zero Gauss prerequisites for r=3,w=0. The sign is the integer quadratic sign
previously pinned by its F11 fifth-power readback. Unit multiplication permutes the same literal
keys. The exact geometric double-transform theorem gives G(1)^2 = −11: the minus sign is
reflection at the same primitive root, not an independent choice of generator. No modular Hankel
condition, actual sign-word attachment, convolution, or final zero count is asserted. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem c22_r3_quadraticSign_zero : c22R3QuadraticSign 0 = 0 := by
  simp [c22R3QuadraticSign]

theorem c22_r3_quadraticSign_neg_one : c22R3QuadraticSign (-1) = -1 := by decide

private theorem c22_r3_quadraticSign_two : c22R3QuadraticSign 2 = -1 := by decide

theorem c22_r3_quadraticSign_values_of_ne_zero (x : ZMod 11) (hx : x ≠ 0) :
    c22R3QuadraticSign x = 1 ∨ c22R3QuadraticSign x = -1 := by
  by_cases h : x^5 = 1 <;> simp [c22R3QuadraticSign,hx,h]

theorem c22_int_sign_eq_of_cast_eq (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (h : (a : ZMod 11) = (b : ZMod 11)) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact False.elim ((by decide : (1 : ZMod 11) ≠ -1)
      (by simpa only [Int.cast_one,Int.cast_neg] using h))
  · exact False.elim ((by decide : (-1 : ZMod 11) ≠ 1)
      (by simpa only [Int.cast_one,Int.cast_neg] using h))
  · rfl

theorem c22_r3_quadraticSign_mul (x y : ZMod 11) :
    c22R3QuadraticSign (x*y) = c22R3QuadraticSign x * c22R3QuadraticSign y := by
  by_cases hx : x = 0
  · simp [hx,c22_r3_quadraticSign_zero]
  by_cases hy : y = 0
  · simp [hy,c22_r3_quadraticSign_zero]
  refine c22_int_sign_eq_of_cast_eq _ _
    (c22_r3_quadraticSign_values_of_ne_zero _ (mul_ne_zero hx hy)) ?_ ?_
  · rcases c22_r3_quadraticSign_values_of_ne_zero x hx with hx' | hx' <;>
      rcases c22_r3_quadraticSign_values_of_ne_zero y hy with hy' | hy' <;>
      simp [hx',hy']
  · simp only [Int.cast_mul,c22_r3_quadraticSign_cast,mul_pow]

private theorem c22_r3_quadraticSign_mul_self (x : ZMod 11) (hx : x ≠ 0) :
    c22R3QuadraticSign x * c22R3QuadraticSign x = 1 := by
  rcases c22_r3_quadraticSign_values_of_ne_zero x hx with h | h <;> simp [h]

/-- G(t) uses the positive power of the fixed root; the exponent is
the representative of the product of the two prime keys. -/
@[expose] def c22R3Gauss {K : Type*} [Field K] (xi : K) (t : ZMod 11) : K :=
  ∑ x : ZMod 11, (c22R3QuadraticSign x : K) * xi ^ (t*x).val

/-- Scaling is a reindexing of the prime keys, not of the root. -/
theorem c22_r3_gauss_scale {K : Type*} [Field K] (xi : K)
    (u t : ZMod 11) (hu : u ≠ 0) :
    c22R3Gauss xi (u*t) = (c22R3QuadraticSign u : K) * c22R3Gauss xi t := by
  let rekey : ZMod 11 ≃ ZMod 11 :=
    { toFun := fun x => u*x
      invFun := fun x => u⁻¹*x
      left_inv := fun x => by simp only [← mul_assoc,inv_mul_cancel₀ hu,one_mul]
      right_inv := fun x => by simp only [← mul_assoc,mul_inv_cancel₀ hu,one_mul] }
  have hSign (x : ZMod 11) :
      (c22R3QuadraticSign u : K) * (c22R3QuadraticSign (u*x) : K) =
        (c22R3QuadraticSign x : K) := by
    rw [← Int.cast_mul,c22_r3_quadraticSign_mul,← mul_assoc,
      c22_r3_quadraticSign_mul_self u hu,one_mul]
  calc
    _ = ∑ y : ZMod 11, (c22R3QuadraticSign u : K) *
        ((c22R3QuadraticSign y : K) * xi ^ (t*y).val) := by
      unfold c22R3Gauss
      refine Fintype.sum_equiv rekey _ _ ?_
      intro x
      change (c22R3QuadraticSign x : K) * xi ^ ((u*t)*x).val =
        (c22R3QuadraticSign u : K) * ((c22R3QuadraticSign (u*x) : K) * xi ^ (t*(u*x)).val)
      rw [show (u*t)*x = t*(u*x) by ring,
        ← mul_assoc (c22R3QuadraticSign u : K) (c22R3QuadraticSign (u*x) : K),hSign x]
    _ = _ := by rw [c22R3Gauss,Finset.mul_sum]

theorem c22_r3_gauss_zero {K : Type*} [Field K] [CharZero K] (xi : K) :
    c22R3Gauss xi 0 = 0 := by
  have h := c22_r3_gauss_scale xi 2 0 (by decide)
  rw [mul_zero,c22_r3_quadraticSign_two,Int.cast_neg,Int.cast_one,neg_one_mul] at h
  have hTwice : (2 : K) * c22R3Gauss xi 0 = 0 := by
    calc
      _ = c22R3Gauss xi 0 + c22R3Gauss xi 0 := two_mul _
      _ = - c22R3Gauss xi 0 + c22R3Gauss xi 0 := congrArg (fun z => z+c22R3Gauss xi 0) h
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp hTwice).resolve_left (by norm_num)

theorem c22_r3_gauss_eq_sign_mul {K : Type*} [Field K] [CharZero K] (xi : K) (t : ZMod 11) :
    c22R3Gauss xi t = (c22R3QuadraticSign t : K) * c22R3Gauss xi 1 := by
  by_cases ht : t = 0
  · simp [ht,c22_r3_gauss_zero,c22_r3_quadraticSign_zero]
  · simpa only [mul_one] using c22_r3_gauss_scale xi t 1 ht

theorem c22_r3_gauss_eq_fourierEval {K : Type*} [Field K] (xi : K)
    (hxi : IsPrimitiveRoot xi 11) (t : ZMod 11) :
    c22R3Gauss xi t = fourierEval xi (fun x => (c22R3QuadraticSign x : K)) t := by
  have hPow (n : ℕ) : xi ^ (n % 11) = xi ^ n := by
    simpa only [← hxi.eq_orderOf] using pow_mod_orderOf xi n
  simp only [c22R3Gauss,fourierEval]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp only [ZMod.val_mul,hPow,mul_comm]

/-- The nonzero Gauss normalization follows from exact geometric
Fourier inversion, with the reflection factor chi(−1)=−1. -/
theorem c22_r3_gauss_square {K : Type*} [Field K] [CharZero K] (xi : K)
    (hxi : IsPrimitiveRoot xi 11) : (c22R3Gauss xi 1)^2 = -(11 : K) := by
  let w : ZMod 11 → K := fun t => (c22R3QuadraticSign t : K)
  have hFG (t : ZMod 11) : fourierEval xi w t = c22R3Gauss xi t :=
    (c22_r3_gauss_eq_fourierEval xi hxi t).symm
  have hWord : fourierEval xi w = fun t => w t * c22R3Gauss xi 1 := by
    funext t
    exact (hFG t).trans (c22_r3_gauss_eq_sign_mul xi t)
  have hLinear : fourierEval xi (fun t => w t * c22R3Gauss xi 1) 1 =
      fourierEval xi w 1 * c22R3Gauss xi 1 := by
    simp only [fourierEval,Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro t _
    ring
  calc
    (c22R3Gauss xi 1)^2 = fourierEval xi w 1 * c22R3Gauss xi 1 := by
      rw [hFG,pow_two]
    _ = fourierEval xi (fun t => w t * c22R3Gauss xi 1) 1 := hLinear.symm
    _ = fourierEval xi (fourierEval xi w) 1 :=
      congrArg (fun f : ZMod 11 → K => fourierEval xi f 1) hWord.symm
    _ = 11 * w (-1) := c22_fourierEval_positive_twice xi hxi w 1
    _ = -(11 : K) := by
      change (11 : K) * (c22R3QuadraticSign (-1) : K) = -(11 : K)
      rw [c22_r3_quadraticSign_neg_one,Int.cast_neg,Int.cast_one,mul_neg,mul_one]

theorem c22_r3_gauss_one_ne_zero {K : Type*} [Field K] [CharZero K] (xi : K)
    (hxi : IsPrimitiveRoot xi 11) : c22R3Gauss xi 1 ≠ 0 := by
  intro h
  have hh := c22_r3_gauss_square xi hxi
  rw [h,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
  exact (neg_ne_zero.mpr (by norm_num : (11 : K) ≠ 0)) hh.symm

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
