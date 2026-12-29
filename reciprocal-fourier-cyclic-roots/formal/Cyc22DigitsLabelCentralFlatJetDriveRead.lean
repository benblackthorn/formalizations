module

public import Cyc22DigitsLabelCentralFlatJetDrive
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open C22Digits.Center (sign scale gauss_eval)

variable (q : C22ProjectiveRoot) (h : F) (y : Labels) (b : Vec ℂ)

theorem train_value (x : F) :
    synth q (train q h y b) x * capWave q (h*x) =
    act (fun i => if y i = x then 11 else 0) b := by
  rw [evaluate_synth]
  simpa only [one_mul,paired_wave,sub_eq_zero] using train_sum q h y b x (fun _ => 1)

theorem drive_value (a v : F) (τ : ℂ) (x : F) :
    synth q (drive a h v τ (train q h y b)) x * capWave q (h*x) =
      beacon q a h v τ y b x := by
  rw [evaluate_synth]
  have he : (∑ r : F, (if r = v then τ else 0) * capWave q ((h-r)*x)) =
      τ * capWave q ((h-v)*x) := by
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · rw [ite_eq_left rfl]
    · intro i _ hi
      rw [ite_eq_right hi,zero_mul]
  have hw : (∑ r, sign a * sign (r-h) * train q h y b r * capWave q ((h-r)*x)) =
      scale q a * act (point y x) b := by
    calc
      _ = sign a * (∑ r, sign (r-h) * train q h y b r * capWave q ((h-r)*x)) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by
        rw [train_sum q h y b x sign]
        simp only [act,gauss_eval,point,scale]
        ring
  simp only [drive,add_mul,Finset.sum_add_distrib,he,hw,beacon]

theorem drive_plain (a : F) :
    drive a h h (-act ones b) (train q h y b) = target a h (train q h y b) := by
  funext r
  by_cases hr : r = h
  · rw [drive,target,ite_eq_left hr,ite_eq_left hr,train_center,sub_eq_add_neg _ (act ones b)]
  · rw [drive,target,ite_eq_right hr,ite_eq_right hr,add_zero,sub_zero]

/-- Scaled signed point action less the sum of the coefficients. -/
abbrev residual (q : C22ProjectiveRoot) (a : F) (y : Labels) (b : Vec ℂ) (x : F) :=
  scale q a * act (point y x) b - act ones b

theorem residual_read (a x : F) :
    synth q (target a h (train q h y b)) x * capWave q (h*x) = residual q a y b x := by
  rw [← drive_plain,drive_value,beacon,sub_self,zero_mul,capWave_zero,mul_one,residual,
    sub_eq_add_neg]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
