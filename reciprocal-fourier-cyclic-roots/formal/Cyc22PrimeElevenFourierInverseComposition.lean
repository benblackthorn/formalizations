module

public import RFProtected_Legendre_Kary_Signed_PrimeFourierSupportBound
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/-! The inverse-root transform returns the same literal ZMod 11 key. There is no reflection of
indices or conjugation of coefficients. The input channels of the raw inverse on the actual
physical parity tags are A+B and A−B, for the original outputs A and B. The two inverse outputs
are 22a and 22b, without treating 22 as a residue unit. No rank, caps or integral normalization.
-/

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

theorem c22CanonicalElevenNonzero : NeZero (11 : ℕ) := ⟨by decide⟩
attribute [local instance] c22CanonicalElevenNonzero

private theorem c22PrimeEleven_pow_add_val {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11) :
    ξ ^ (a+b).val = ξ ^ a.val * ξ ^ b.val := by
  calc
    _ = ξ ^ ((a.val+b.val) % 11) :=
      congrArg (fun k : ℕ => ξ ^ k) (ZMod.val_add a b)
    _ = ξ ^ (a.val+b.val) := by
      simpa only [hξ.eq_orderOf] using pow_mod_orderOf ξ (a.val+b.val)
    _ = _ := pow_add ξ a.val b.val

private theorem c22PrimeEleven_pow_mul_val {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11) :
    ξ ^ (a.val*b.val) = ξ ^ (a*b).val := by
  calc
    _ = ξ ^ ((a.val*b.val) % 11) := by
      simpa only [hξ.eq_orderOf] using (pow_mod_orderOf ξ (a.val*b.val)).symm
    _ = _ := congrArg (fun k : ℕ => ξ ^ k) (ZMod.val_mul a b).symm

private theorem c22PrimeEleven_inverseKernel {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (x y z : ZMod 11) :
    ξ ^ (y.val*z.val) * (ξ⁻¹) ^ (x.val*y.val) = (ξ ^ (z-x).val) ^ y.val := by
  have hAdd := c22PrimeEleven_pow_add_val hξ ((z-x)*y) (x*y)
  have hArg : (z-x)*y + x*y = y*z := by ring
  rw [hArg] at hAdd
  have hNZ : ξ ^ (x*y).val ≠ 0 := pow_ne_zero _ (hξ.ne_zero (by decide))
  calc
    _ = ξ ^ (y*z).val * (ξ ^ (x*y).val)⁻¹ := by
      rw [inv_pow,c22PrimeEleven_pow_mul_val hξ y z,c22PrimeEleven_pow_mul_val hξ x y]
    _ = ξ ^ ((z-x)*y).val := by
      rw [hAdd,mul_assoc,mul_inv_cancel₀ hNZ,mul_one]
    _ = _ := by rw [← c22PrimeEleven_pow_mul_val hξ (z-x) y,pow_mul]

private theorem c22PrimeEleven_geomSum {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (d : ZMod 11) :
    (∑ y : ZMod 11, (ξ ^ d.val) ^ y.val) = if d = 0 then (11 : K) else 0 := by
  by_cases hd : d = 0
  · subst d
    simp [ZMod.card,nsmul_eq_mul]
  · rw [ite_eq_right hd]
    have hdVal : d.val ≠ 0 := fun h => hd ((ZMod.val_eq_zero d).mp h)
    have hNoDiv : ¬ (11 : ℕ) ∣ d.val := fun h =>
      (not_le_of_gt (ZMod.val_lt d)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hdVal) h)
    have hPrim : IsPrimitiveRoot (ξ ^ d.val) 11 :=
      hξ.pow_of_coprime d.val
        (((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr hNoDiv).symm)
    calc
      _ = ∑ i : Fin 11, (ξ ^ d.val) ^ ((ZMod.finEquiv 11) i).val :=
        ((ZMod.finEquiv 11).toEquiv.sum_comp (fun y : ZMod 11 => (ξ ^ d.val) ^ y.val)).symm
      _ = ∑ i : Fin 11, (ξ ^ d.val) ^ i.val := rfl
      _ = ∑ i ∈ Finset.range 11, (ξ ^ d.val) ^ i :=
        (Finset.sum_range (n := 11) (fun i : ℕ => (ξ ^ d.val) ^ i)).symm
      _ = 0 := hPrim.geom_sum_eq_zero (by decide)

/-- Prime orthogonality for the existing positive Fourier convention. -/
theorem c22PrimeEleven_fourierEval_inverse_comp_apply {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (w : ZMod 11 → K) (x : ZMod 11) :
    fourierEval (ξ⁻¹) (fourierEval ξ w) x = (11 : K) * w x := by
  change (∑ y : ZMod 11, (∑ z : ZMod 11, w z * ξ ^ (y.val*z.val)) *
    (ξ⁻¹) ^ (x.val*y.val)) = _
  calc
    _ = ∑ y : ZMod 11, ∑ z : ZMod 11,
        w z * (ξ ^ (y.val*z.val) * (ξ⁻¹) ^ (x.val*y.val)) := by
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro z _
      exact mul_assoc _ _ _
    _ = ∑ z : ZMod 11, w z * (∑ y : ZMod 11, (ξ ^ (z-x).val) ^ y.val) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro z _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [c22PrimeEleven_inverseKernel hξ x y z]
    _ = w x * (∑ y : ZMod 11, (ξ ^ (x-x).val) ^ y.val) := by
      refine Finset.sum_eq_single_of_mem x (Finset.mem_univ x) ?_
      intro z _ hzx
      rw [c22PrimeEleven_geomSum hξ,ite_eq_right (sub_ne_zero.mpr hzx),mul_zero]
    _ = _ := by
      rw [c22PrimeEleven_geomSum hξ,sub_self,ite_eq_left rfl,mul_comm]

private theorem c22PrimeEleven_fourierEval_two_mul {K : Type*} [Field K]
    (η : K) (w : ZMod 11 → K) (x : ZMod 11) :
    fourierEval η (fun r => (2 : K) * w r) x = (2 : K) * fourierEval η w x := by
  simp only [fourierEval,mul_assoc,Finset.mul_sum]

/-- The inverse parity-0 output takes the sum of the two actual
forward outputs and parity 1 takes their difference. Original keys
and the two physical parity positions stay unchanged. -/
theorem c22PrimeEleven_fourierEval_inverse_channels {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K) :
    let A := fourierEval ξ (fun x => a x+b x)
    let B := fourierEval ξ (fun x => a x-b x)
    fourierEval (ξ⁻¹) (fun y => A y+B y) = (fun x => (22 : K)*a x) ∧
      fourierEval (ξ⁻¹) (fun y => A y-B y) = (fun x => (22 : K)*b x) := by
  intro A B
  have hPlus : (fun y => A y+B y) = fun y => (2 : K) * fourierEval ξ a y := by
    funext y
    simp only [A,B,fourierEval,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  have hMinus : (fun y => A y-B y) = fun y => (2 : K) * fourierEval ξ b y := by
    funext y
    simp only [A,B,fourierEval,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  constructor
  · rw [hPlus]
    funext x
    rw [c22PrimeEleven_fourierEval_two_mul,c22PrimeEleven_fourierEval_inverse_comp_apply hξ]
    ring
  · rw [hMinus]
    funext x
    rw [c22PrimeEleven_fourierEval_two_mul,c22PrimeEleven_fourierEval_inverse_comp_apply hξ]
    ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
