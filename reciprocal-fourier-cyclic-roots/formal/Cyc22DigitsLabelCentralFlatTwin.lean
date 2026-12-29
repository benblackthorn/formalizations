module

public import Cyc22DigitsLabelCentralFlatSynthesis
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Cyc22DigitsLabelCentralFlatReadback

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (sign gauss gauss_eval entry scale)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Two shifted waves with separate complex amplitudes. -/
@[expose] def twin (q : C22ProjectiveRoot) (h y z : F) (u v : ℂ) (r : F) : ℂ :=
  capWave q ((r-h)*y)*u + capWave q ((r-h)*z)*v

/-- Sign-modulated signal with a correction at the marked site. -/
@[expose] def target (a h : F) (M : Signal) (r : F) : ℂ :=
  sign a * sign (r-h) * M r - if r = h then M h else 0

variable (q : C22ProjectiveRoot) (h x y z : F) (u v : ℂ)

theorem twin_centre : twin q h y z u v h = u+v := by
  rw [twin,sub_self,zero_mul,zero_mul,capWave_zero,one_mul,one_mul]

theorem evaluate_synth (M : Signal) :
    synth q M x * capWave q (h*x) = ∑ r : F, M r * capWave q ((h-r)*x) := by
  rw [synth,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_assoc,← capWave_add,show -(r*x)+h*x = (h-r)*x by ring]

/-- The phase on moving the column centre to zero is kept at
the original evaluation site x. -/
theorem shifted_sum (p : Signal) :
    (∑ r : F, p (r-h) * capWave q ((r-h)*y) * capWave q ((h-r)*x)) =
      ∑ t : F, p t * capWave q (t*(y-x)) := by
  let e : F ≃ F := ⟨fun r => r-h,fun r => r+h,fun _ => sub_add_cancel _ _,
    fun _ => add_sub_cancel_right _ _⟩
  rw [← Equiv.sum_comp e (fun t => p t * capWave q (t*(y-x)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  change _ = p (r-h) * capWave q ((r-h)*(y-x))
  rw [mul_assoc,← capWave_add,show (r-h)*y+(h-r)*x = (r-h)*(y-x) by ring]

theorem twin_sum (p : Signal) :
    (∑ r : F, p (r-h) * twin q h y z u v r * capWave q ((h-r)*x)) =
      (∑ t : F, p t * capWave q (t*(y-x)))*u +
      (∑ t : F, p t * capWave q (t*(z-x)))*v := by
  rw [← shifted_sum q h x y p,← shifted_sum q h x z p,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold twin
  ring

theorem twin_signal :
    synth q (twin q h y z u v) x * capWave q (h*x) =
      (if y = x then (11 : ℂ) else 0)*u + (if z = x then (11 : ℂ) else 0)*v := by
  rw [evaluate_synth]
  simpa only [one_mul,paired_wave,sub_eq_zero] using twin_sum q h x y z u v (fun _ => 1)

theorem target_signal (a : F) :
    synth q (target a h (twin q h y z u v)) x * capWave q (h*x) =
      entry q a x y*u + entry q a x z*v := by
  rw [evaluate_synth]
  have hs (l m n : ℂ) : (l-m)*n = l*n-m*n := sub_mul _ _ _
  simp only [target,hs,Finset.sum_sub_distrib,mul_assoc]
  have he (M : Signal) :
      (∑ r : F, (if r = h then M h else 0) * capWave q ((h-r)*x)) = M h := by
    rw [Finset.sum_eq_single_of_mem h (Finset.mem_univ _)]
    · rw [ite_eq_left rfl,sub_self,zero_mul,capWave_zero,mul_one]
    · intro r _ hr
      rw [ite_eq_right hr,zero_mul]
  have hm := twin_sum q h x y z u v sign
  rw [gauss_eval,gauss_eval] at hm
  simp only [mul_assoc] at hm
  rw [he,← Finset.mul_sum,hm,twin_centre]
  unfold C22Digits.Center.tone scale
  ring

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
