module

import Cyc22SixSingleCircle
public import Cyc22DigitsLabelCentralFlatPairRank
import Mathlib.Analysis.Complex.Basic
import Cyc22DigitsLabelCentralFlatGaussSquare

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → wave_inj

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (scale entry alternatives sign_zero real_sign scale_conj scale_ne)
open scoped ComplexConjugate
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The odd part of (x−1)^11, without dividing by 2x. -/
private def oddFactor (t : ℂ) : ℂ :=
  2*(t^5 + 55*t^4 + 330*t^3 + 462*t^2 + 165*t + 11)

private theorem odd_identity (x : ℂ) :
    (x-1)^11 - (-x-1)^11 = oddFactor (x^2) * x := by
  unfold oddFactor
  ring

private theorem odd_ne : oddFactor (-11) ≠ 0 := by norm_num [oddFactor]

variable {s y z a : F} {q : C22ProjectiveRoot}

private theorem odd_entry (q : C22ProjectiveRoot) (ha : a ≠ 0) (s y : F) :
    entry q a s y ^ 11 - conj (entry q a s y ^ 11) =
      oddFactor (-11) * scale q a * hit s y := by
  change (scale q a * hit s y - 1)^11 - conj ((scale q a * hit s y - 1)^11) = _
  have he : conj (hit s y) = hit s y := real_sign _
  rw [map_pow,map_sub,map_mul,map_one,scale_conj,he,neg_mul,odd_identity,mul_assoc]
  by_cases h : y-s = 0
  · have hz : hit s y = 0 := by rw [hit,C22Digits.Center.tone,h,sign_zero]
    rw [hz,mul_zero,mul_zero,mul_zero]
  · have ht : hit s y ^ 2 = 1 := by
      unfold hit C22Digits.Center.tone
      rcases alternatives h with h'|h' <;> rw [h'] <;> ring
    rw [mul_pow,scale_square q ha,ht,mul_one]

theorem entry_power (ha : a ≠ 0)
    (he : entry q a s y ^ 11 = entry q a s z ^ 11) : hit s y = hit s z := by
  apply mul_left_cancel₀ (mul_ne_zero odd_ne (scale_ne q ha))
  rw [← odd_entry q ha,← odd_entry q ha,he]

theorem wave_order (q : C22ProjectiveRoot) (r : F) : capWave q r ^ 11 = 1 := by
  rw [capWave,← pow_mul,mul_comm, pow_mul,
    (c22ActualCRTPrimeRoot_isPrimitiveRoot q).pow_eq_one,one_pow]

/-- On the real sign fibre, the only possible zero of the
second transform is the actual centre, and only for a diagonal. -/
theorem response_zero {h r : F} (ha : a ≠ 0) (hyz : y ≠ z) :
    response q h a y z s r = 0 ↔ diagonal y z s ∧ r = h := by
  constructor
  · intro he
    rw [response,twin,mul_neg,← sub_eq_add_neg,sub_eq_zero] at he
    have hp := congrArg (fun x : ℂ => x^11) he
    simp only [mul_pow,wave_order,one_mul] at hp
    have hd : hit s y = hit s z := entry_power ha hp.symm
    have hE : entry q a s y = entry q a s z := by
      change scale q a * hit s y - 1 = scale q a * hit s z - 1
      rw [hd]
    rw [hE] at he
    have hx := wave_inj q (mul_right_cancel₀ (entry_ne q ha s z) he)
    have hz : (r-h)*(y-z) = 0 := by rw [mul_sub,hx,sub_self]
    exact ⟨hd,sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hyz))⟩
  · rintro ⟨hd,rfl⟩
    rw [response,twin_centre]
    change scale q a * hit s z - 1 + -(scale q a * hit s y - 1) = 0
    unfold diagonal at hd
    rw [hd,add_neg_cancel]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
