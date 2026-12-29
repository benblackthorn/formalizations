module

public import Cyc22DigitsLabelCentralFlatQuadSignals
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

theorem train_sum4 (q : C22ProjectiveRoot) (h : F) (y : Quartet) (z : Four ℂ)
    (x : F) (p : Signal) :
    (∑ r, p (r-h) * train4 q h y z r * capWave q ((h-r)*x)) =
      (∑ t, p t * capWave q (t*(y.1-x)))*z.1 +
      act (fun i => ∑ t, p t * capWave q (t*(y.2 i-x))) z.2 := by
  rw [← shifted_sum q h x y.1 p,Finset.sum_mul,← train_sum q h y.2 z.2 x p,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold train4 wave4 train
  ring

theorem inverse4 (q : C22ProjectiveRoot) (h : F) (y : Quartet) (z : Four ℂ) (x : F) :
    synth q (train4 q h y z) x * capWave q (h*x) =
      (if y.1 = x then 11 else 0)*z.1 +
        act (fun i => if y.2 i = x then 11 else 0) z.2 := by
  rw [evaluate_synth]
  simpa only [one_mul,paired_wave,sub_eq_zero] using train_sum4 q h y z x (fun _ => 1)

theorem drive4 (q : C22ProjectiveRoot) (a h : F) (y : Quartet)
    (z : Four ℂ) (x : F) (v : F) (τ : ℂ) :
    synth q (drive a h v τ (train4 q h y z)) x * capWave q (h*x) =
      scale q a * row4 y z x + τ * capWave q ((h-v)*x) := by
  rw [evaluate_synth]
  have he : (∑ r : F, (if r = v then τ else 0) * capWave q ((h-r)*x)) =
      τ * capWave q ((h-v)*x) := by
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · rw [ite_eq_left rfl]
    · intro i _ hi
      rw [ite_eq_right hi,zero_mul]
  have hw : (∑ r, sign a * sign (r-h) * train4 q h y z r * capWave q ((h-r)*x)) =
      scale q a * row4 y z x := by
    calc
      _ = sign a * (∑ r, sign (r-h) * train4 q h y z r * capWave q ((h-r)*x)) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by
        rw [train_sum4 q h y z x sign]
        simp only [row4,act,gauss_eval,point,scale]
        ring
  simp only [drive,add_mul,Finset.sum_add_distrib,he,hw]

theorem residual4_read (q : C22ProjectiveRoot) (a h : F) (y : Quartet)
    (z : Four ℂ) (x : F) :
    synth q (target a h (train4 q h y z)) x * capWave q (h*x) =
      residual4 q a y z x := by
  have he : target a h (train4 q h y z) = drive a h h (-total4 z) (train4 q h y z) := by
    funext r
    by_cases hr : r = h
    · rw [target,drive,ite_eq_left hr,ite_eq_left hr,train_center4,sub_eq_add_neg _ (total4 z)]
    rw [target,drive,ite_eq_right hr,ite_eq_right hr,add_zero,sub_zero]
  rw [he,drive4,sub_self,zero_mul,capWave_zero,mul_one,residual4,sub_eq_add_neg]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
