module

public import Cyc22CapWave
import Cyc22SixSingleCircle
public import Cyc22DigitsLabelCentralAgreement
public import Mathlib.Analysis.Complex.Basic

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

theorem real_sign (x : F) : conj (sign x) = sign x := by
  by_cases h : x = 0
  · rw [h,sign_zero,map_zero]
  rcases alternatives h with h|h <;> rw [h] <;> simp

variable (q : C22ProjectiveRoot)

theorem conj_wave (x : F) : conj (capWave q x) = capWave q (-x) := by
  have h : ‖capWave q x‖ = 1 := by
    rw [capWave,norm_pow,
      Complex.norm_eq_one_of_pow_eq_one (c22ActualCRTPrimeRoot_isPrimitiveRoot q).pow_eq_one
        (by decide),one_pow]
  apply mul_left_cancel₀ (capWave_ne q x)
  rw [Complex.mul_conj',h,Complex.ofReal_one,one_pow,← capWave_add,add_neg_cancel,capWave_zero]

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → wave_inj

/-- Distinct eleventh-root phases cannot have a nonzero real
ratio. No division by an unknown character difference. -/
theorem phase_compare {r s : F} (hr : r ≠ s) {a b : ℂ}
    (ha : conj a = a) (hb : conj b = b)
    (h : a * capWave q r = b * capWave q s) : a = 0 := by
  have e := congrArg (fun z : ℂ => conj z) h
  simp only [map_mul,ha,hb,conj_wave] at e
  by_contra hn
  have ht : capWave q (r + -s) = capWave q (-r + s) := by
    rw [capWave_add,capWave_add]
    apply mul_left_cancel₀ hn
    rw [← mul_assoc,← mul_assoc,h,e]
    ring
  have he := wave_inj q ht
  apply hr
  apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
  calc
    _ = (r + -s) + (r+s) := by ring
    _ = _ := by rw [he]; ring

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
