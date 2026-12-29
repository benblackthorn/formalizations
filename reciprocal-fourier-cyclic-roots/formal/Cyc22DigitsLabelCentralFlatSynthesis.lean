module

public import Cyc22CapWave
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Integral inverse synthesis, retaining the factor eleven. -/
@[expose] def synth (q : C22ProjectiveRoot) (M : Signal) (x : F) : ℂ :=
  ∑ r : F, M r * capWave q (-(r*x))

variable (q : C22ProjectiveRoot)

theorem paired_wave (t : F) :
    (∑ x : F, capWave q (x*t)) = if t = 0 then 11 else 0 := by
  by_cases h : t = 0
  · simp only [h,mul_zero,capWave_zero,Finset.sum_const,Finset.card_univ,
      ZMod.card,nsmul_eq_mul,mul_one,ite_true]; norm_num
  · rw [capWave_sum q h,ite_eq_right h]

theorem ft_synth (M : Signal) (r : F) : ft q (synth q M) r = 11 * M r := by
  rw [ft_wave]
  simp only [synth,Finset.sum_mul,mul_assoc,← capWave_add]
  rw [Finset.sum_comm]
  have hz (t : F) :
      (∑ x : F, M t * capWave q (-(t*x)+r*x)) =
      M t * (if r = t then 11 else 0) := by
    simp only [show ∀ x : F, -(t*x)+r*x = x*(r-t) from fun x => by ring,
      ← Finset.mul_sum,paired_wave,sub_eq_zero]
  simp only [hz]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · rw [ite_eq_left rfl,mul_comm]
  · intro t _ ht
    rw [ite_eq_right (Ne.symm ht),mul_zero]

theorem synth_ft (A : Signal) (x : F) : synth q (ft q A) x = 11 * A x := by
  simp only [synth,ft_wave,Finset.sum_mul,mul_assoc,← capWave_add]
  rw [Finset.sum_comm]
  have hz (t : F) :
      (∑ r : F, A t * capWave q (r*t + -(r*x))) =
      A t * (if x = t then 11 else 0) := by
    simp only [show ∀ r : F, r*t + -(r*x) = r*(t-x) from fun r => by ring,
      ← Finset.mul_sum,paired_wave,sub_eq_zero,show t = x ↔ x = t from eq_comm]
  simp only [hz]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [ite_eq_left rfl,mul_comm]
  · intro t _ ht
    rw [ite_eq_right (Ne.symm ht),mul_zero]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
