module

public import Cyc22PaleyLineTypes
import Mathlib.Basic.Complex.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- The two consecutive digit readings satisfy a prescribed linear equation. -/
abbrev OnDigitLine (a b c : ℂ) (z : F) : Prop :=
  a * (signedDigit z : ℂ) + b * (signedDigit (z-1) : ℂ) = c

variable {a b c : ℂ} {x y z : F}

theorem equal_coordinates (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : OnDigitLine a b c x) (hy : OnDigitLine a b c y) :
    signedDigit x = signedDigit y ↔ signedDigit (x-1) = signedDigit (y-1) := by
  have he := hx.trans hy.symm
  constructor
  · intro h
    rw [h] at he
    have hf := mul_left_cancel₀ hb (add_left_cancel he)
    exact_mod_cast hf
  · intro h
    rw [h] at he
    have hf := mul_left_cancel₀ ha (add_right_cancel he)
    exact_mod_cast hf

theorem on_type (hx : OnDigitLine a b c x) (h : x ∈ digitFibre y) :
    OnDigitLine a b c y := by
  obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp h).2
  unfold OnDigitLine at hx
  rw [h₁,h₂] at hx
  exact hx

private theorem line_difference (hx : OnDigitLine a b c x) (hy : OnDigitLine a b c y) :
    a * ((signedDigit y : ℂ) - signedDigit x) =
      -(b * ((signedDigit (y-1) : ℂ) - signedDigit (x-1))) := by
  apply eq_neg_of_add_eq_zero_left
  rw [mul_sub,mul_sub,sub_add_sub_comm,show a * (signedDigit y : ℂ) +
    b * (signedDigit (y-1) : ℂ) = c from hy,
    show a * (signedDigit x : ℂ) + b * (signedDigit (x-1) : ℂ) = c from hx,sub_self]

theorem line_integer_zero (ha : a ≠ 0)
    (hx : OnDigitLine a b c x) (hy : OnDigitLine a b c y) (hz : OnDigitLine a b c z) :
    lineValue x y z = 0 := by
  have he : (lineValue x y z : ℂ) = 0 := by
    simp only [lineValue,Int.cast_sub,Int.cast_mul]
    apply mul_left_cancel₀ ha
    rw [mul_sub,mul_zero,← mul_assoc,← mul_assoc,line_difference hx hz,line_difference hx hy]
    ring
  exact_mod_cast he

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
