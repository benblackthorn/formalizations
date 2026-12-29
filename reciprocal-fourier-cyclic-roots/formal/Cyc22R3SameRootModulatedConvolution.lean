module

public import Cyc22R2TwoSiteFourierEvaluation
public import Cyc22R3ActualSameRootGauss

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement (c22R2PrimeCharacter_ne_zero)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement (c22R2PrimeCharacter_add)

/-! Characteristic-zero w=0 convolution at one supplied primitive root. Modulation translates
the sole missing mode m to zero without changing any input label or support. Under the supplied
literal Fourier sign relation, the inverse is the quadratic-sign translate sum with exact scalar
−epsilon*G(1)/11. The minus sign is chi(−1) from j−x. The original labelled coefficient supports
are retained separately from the modular residues. This file does not recover the literal sign
relation from the reverse normalization, does not bound any zeros, and does not claim the
exceptional case is excluded. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)
open C22MatchedJointNormalizedCRT (coefficientSupport mem_coefficientSupport)

private theorem c22_r3_pow_mod_eleven {K : Type*} [Field K] (xi : K)
    (hxi : IsPrimitiveRoot xi 11) (n : ℕ) : xi^(n % 11) = xi^n := by
  simpa only [← hxi.eq_orderOf] using pow_mod_orderOf xi n

theorem c22_r3_fourierEval_sum_primePhase {K : Type*} [Field K] (xi : K)
    (hxi : IsPrimitiveRoot xi 11) (w : ZMod 11 → K) (r : ZMod 11) :
    fourierEval xi w r = ∑ x : ZMod 11, w x * c22R2PrimeCharacter xi (r*x) := by
  simp only [fourierEval,c22R2PrimeCharacter]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp only [ZMod.val_mul,c22_r3_pow_mod_eleven xi hxi]

/-- Multiplication by the phase at the missing mode leaves the
original key x unchanged. -/
@[expose] def c22R3ModulatedWord {K : Type*} [Field K] (xi : K) (m : ZMod 11)
    (w : ZMod 11 → K) (x : ZMod 11) : K := c22R2PrimeCharacter xi (m*x) * w x

theorem c22_r3_modulatedWord_fourierEval {K : Type*} [Field K] (xi : K)
    (hxi : IsPrimitiveRoot xi 11) (m : ZMod 11) (w : ZMod 11 → K) (r : ZMod 11) :
    fourierEval xi (c22R3ModulatedWord xi m w) r = fourierEval xi w (r+m) := by
  rw [c22_r3_fourierEval_sum_primePhase xi hxi (c22R3ModulatedWord xi m w) r,
    c22_r3_fourierEval_sum_primePhase xi hxi w (r+m)]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [c22R3ModulatedWord,add_mul,c22R2PrimeCharacter_add hxi]
  ring

theorem c22_r3_missing_mode_modulated_sum_zero {K : Type*} [Field K] (xi : K)
    (hxi : IsPrimitiveRoot xi 11) (m : ZMod 11) (b : ZMod 11 → K)
    (hMissing : fourierEval xi b m = 0) :
    (∑ j : ZMod 11, c22R3ModulatedWord xi m b j) = 0 := by
  have h := c22_r3_modulatedWord_fourierEval xi hxi m b 0
  rw [zero_add,hMissing] at h
  simpa only [fourierEval,ZMod.val_zero,zero_mul,mul_zero,pow_zero,mul_one,one_mul] using h

theorem c22_r3_modulatedWord_support {K : Type*} [Field K] (xi : K)
    (hxi : IsPrimitiveRoot xi 11) (m : ZMod 11) (w : ZMod 11 → K) :
    coefficientSupport (c22R3ModulatedWord xi m w) = coefficientSupport w := by
  ext x
  simp only [mem_coefficientSupport,c22R3ModulatedWord]
  exact ⟨fun h hz => h (by rw [hz,mul_zero]),mul_ne_zero (c22R2PrimeCharacter_ne_zero hxi _)⟩

private theorem c22_r3_sum_modulated_on_support {K : Type*} [Field K] (xi : K)
    (m : ZMod 11) (w f : ZMod 11 → K) :
    (∑ x ∈ coefficientSupport w, c22R3ModulatedWord xi m w x * f x) =
      ∑ x : ZMod 11, c22R3ModulatedWord xi m w x * f x := by
  classical
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x _ hx
  have h0 : w x = 0 := by
    by_contra h
    exact hx ((mem_coefficientSupport w x).mpr h)
  simp only [c22R3ModulatedWord,h0,mul_zero,zero_mul]

theorem c22_r3_quadraticSign_reverse_difference (x j : ZMod 11) :
    c22R3QuadraticSign (j-x) = -c22R3QuadraticSign (x-j) := by
  rw [show j-x = (-1)*(x-j) by ring,c22_r3_quadraticSign_mul,
    c22_r3_quadraticSign_neg_one,neg_one_mul]

/-- Negated signed unit Gauss sum divided by eleven. -/
def c22R3GaussFactor {K : Type*} [Field K] (xi eps : K) : K := -(eps * c22R3Gauss xi 1) / 11

theorem c22_r3_gaussFactor_ne_zero {K : Type*} [Field K] [CharZero K] (xi eps : K)
    (hxi : IsPrimitiveRoot xi 11) (heps : eps ≠ 0) : c22R3GaussFactor xi eps ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (mul_ne_zero heps (c22_r3_gauss_one_ne_zero xi hxi))) (by norm_num)

private theorem c22_r3_centered_fourier_sign_convolution {K : Type*} [Field K] [CharZero K]
    (xi : K) (hxi : IsPrimitiveRoot xi 11) (a b : ZMod 11 → K) (eps : K)
    (hSign : ∀ y, fourierEval xi a y = eps * (c22R3QuadraticSign y : K) * fourierEval xi b y)
    (x : ZMod 11) :
    a x = c22R3GaussFactor xi eps * ∑ j : ZMod 11, b j * (c22R3QuadraticSign (x-j) : K) := by
  have hExpand :
      (11 : K) * a x =
        -(eps * c22R3Gauss xi 1) * ∑ j : ZMod 11, b j * (c22R3QuadraticSign (x-j) : K) := by
    calc
      _ = fourierEval xi (fourierEval xi a) (-x) := by
        simpa only [neg_neg] using (c22_fourierEval_positive_twice xi hxi a (-x)).symm
      _ = ∑ y : ZMod 11, (eps * (c22R3QuadraticSign y : K) * fourierEval xi b y) *
          c22R2PrimeCharacter xi ((-x)*y) := by
        rw [c22_r3_fourierEval_sum_primePhase xi hxi (fourierEval xi a) (-x)]
        exact Finset.sum_congr rfl (fun y _ => by rw [hSign y])
      _ = ∑ y : ZMod 11, ∑ j : ZMod 11,
          (eps * (c22R3QuadraticSign y : K) * (b j * c22R2PrimeCharacter xi (y*j))) *
            c22R2PrimeCharacter xi ((-x)*y) := by
        simp only [c22_r3_fourierEval_sum_primePhase xi hxi b,Finset.mul_sum,Finset.sum_mul]
      _ = ∑ j : ZMod 11, ∑ y : ZMod 11,
          (eps*b j) * ((c22R3QuadraticSign y : K) * c22R2PrimeCharacter xi ((j-x)*y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun y _ => ?_))
        have hPhase := (c22R2PrimeCharacter_add hxi (y*j) ((-x)*y)).symm
        rw [show y*j+(-x)*y = (j-x)*y by ring] at hPhase
        rw [← hPhase]
        ring
      _ = ∑ j : ZMod 11, (eps*b j) * c22R3Gauss xi (j-x) := by
        simp only [c22R3Gauss,c22R2PrimeCharacter,Finset.mul_sum]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [c22_r3_gauss_eq_sign_mul xi (j-x),c22_r3_quadraticSign_reverse_difference,
          Int.cast_neg]
        ring
  have h11 : (11 : K) ≠ 0 := by norm_num
  have hDiv : a x = (-(eps * c22R3Gauss xi 1) *
      (∑ j : ZMod 11, b j * (c22R3QuadraticSign (x-j) : K))) / 11 :=
    (eq_div_iff h11).mpr ((mul_comm _ (11 : K)).trans hExpand)
  rw [hDiv,c22R3GaussFactor]
  simp only [div_eq_mul_inv]
  ring

/-- The genuine char-zero sign relation is an input, not deduced by
lifting residue equalities. At the original missing mode both rows
are zero. The output is the exact identity on unchanged label x. -/
theorem c22_r3_labeled_modulated_three_translate {K : Type*} [Field K] [CharZero K]
    (xi : K) (hxi : IsPrimitiveRoot xi 11) (a b : ZMod 11 → K)
    (m : ZMod 11) (eps : K) (heps : eps ≠ 0) (hThree : (coefficientSupport b).card = 3)
    (hMissing : fourierEval xi a m = 0 ∧ fourierEval xi b m = 0)
    (hSign : ∀ y ≠ m, fourierEval xi a y =
      eps * (c22R3QuadraticSign (y-m) : K) * fourierEval xi b y) :
    let aM := c22R3ModulatedWord xi m a
    let bM := c22R3ModulatedWord xi m b
    let T := coefficientSupport b
    let kappa := c22R3GaussFactor xi eps
    kappa ≠ 0 ∧ T.card = 3 ∧ coefficientSupport aM = coefficientSupport a ∧
    coefficientSupport bM = T ∧
    (∑ j ∈ T, bM j) = 0 ∧
    ∀ x, aM x = kappa * ∑ j ∈ T, bM j * (c22R3QuadraticSign (x-j) : K) := by
  let aM := c22R3ModulatedWord xi m a
  let bM := c22R3ModulatedWord xi m b
  have hCentered (y : ZMod 11) :
      fourierEval xi aM y = eps * (c22R3QuadraticSign y : K) * fourierEval xi bM y := by
    change fourierEval xi (c22R3ModulatedWord xi m a) y =
      eps * (c22R3QuadraticSign y : K) * fourierEval xi (c22R3ModulatedWord xi m b) y
    rw [c22_r3_modulatedWord_fourierEval xi hxi m a,c22_r3_modulatedWord_fourierEval xi hxi m b]
    by_cases hy : y = 0
    · simp only [hy,zero_add,hMissing.1,c22_r3_quadraticSign_zero,Int.cast_zero,mul_zero,zero_mul]
    · have hym : y+m ≠ m := by
        intro h
        exact hy (add_right_cancel (h.trans (zero_add m).symm))
      simpa only [add_sub_cancel_right] using hSign (y+m) hym
  have hbSupportSum : (∑ j ∈ coefficientSupport b, bM j) = 0 := by
    calc
      _ = ∑ j : ZMod 11, bM j := by
        simpa only [mul_one] using c22_r3_sum_modulated_on_support xi m b (fun _ => 1)
      _ = 0 := c22_r3_missing_mode_modulated_sum_zero xi hxi m b hMissing.2
  refine ⟨c22_r3_gaussFactor_ne_zero xi eps hxi heps,hThree,
    c22_r3_modulatedWord_support xi hxi m a,c22_r3_modulatedWord_support xi hxi m b,
    hbSupportSum,?_⟩
  intro x
  change aM x = c22R3GaussFactor xi eps *
    ∑ j ∈ coefficientSupport b, c22R3ModulatedWord xi m b j * (c22R3QuadraticSign (x-j) : K)
  rw [c22_r3_sum_modulated_on_support xi m b (fun j => (c22R3QuadraticSign (x-j) : K))]
  exact c22_r3_centered_fourier_sign_convolution xi hxi aM bM eps hCentered x

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
