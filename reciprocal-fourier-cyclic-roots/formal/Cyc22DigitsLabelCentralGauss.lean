module

public import Cyc22DigitsLabelCentralPhase
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open scoped ComplexConjugate

variable (q : C22ProjectiveRoot)

/-- Gauss sum of the quadratic signs modulo eleven. -/
@[expose] def gauss : ℂ := ∑ x : F, sign x * capWave q x

private theorem sign_sum : (∑ x : F, sign x) = 0 := by
  have e := Equiv.sum_comp (Equiv.neg F) sign
  have he : (∑ x : F, sign (-x)) = ∑ x : F, sign x := e
  simp only [sign_neg,Finset.sum_neg_distrib] at he
  have h : (2 : ℂ) * (∑ x : F, sign x) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp he.symm
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

theorem gauss_eval (t : F) :
    (∑ x : F, sign x * capWave q (x*t)) = sign t * gauss q := by
  by_cases h : t = 0
  · simp only [h,mul_zero,capWave_zero,mul_one,sign_zero,zero_mul,sign_sum]
  let e : F ≃ F := ⟨fun x => x*t,fun x => x/t,
    fun x => mul_div_cancel_right₀ x h,fun x => div_mul_cancel₀ x h⟩
  have he := Equiv.sum_comp e (fun x => sign x * capWave q x)
  rw [gauss,← he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = sign t * (sign (x*t) * capWave q (x*t))
  rw [sign_mul]
  rcases alternatives h with ht|ht <;> rw [ht] <;> ring

theorem gauss_ne : gauss q ≠ 0 := by
  intro hz
  have h : Zeros Finset.univ (ft q sign) := by
    intro t _
    rw [ft_wave]
    calc
      _ = ∑ x : F, sign x * capWave q (x*t) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_comm t]
      _ = 0 := by rw [gauss_eval,hz,mul_zero]
  have he := prime_cut (q := q) (X := Finset.univ) (fun i _ => Finset.mem_univ i)
    h le_rfl
  exact sign_ne (by decide : (1 : F) ≠ 0) (congrFun he 1)

theorem gauss_conj : conj (gauss q) = -gauss q := by
  have ht := gauss_eval q (-1)
  have h1 : sign 1 = 1 := by simp [sign]
  rw [sign_neg,h1,neg_one_mul] at ht
  conv_lhs =>
    rw [gauss,map_sum]
    simp only [map_mul,real_sign,conj_wave]
  simpa only [mul_neg_one] using ht

/-- Gauss sum multiplied by the quadratic sign of the parameter. -/
@[expose] def scale (a : F) : ℂ := sign a * gauss q

theorem scale_ne {a : F} (ha : a ≠ 0) : scale q a ≠ 0 :=
  mul_ne_zero (sign_ne ha) (gauss_ne q)

theorem scale_conj (a : F) : conj (scale q a) = -scale q a := by
  rw [scale,map_mul,real_sign,gauss_conj,mul_neg]

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
