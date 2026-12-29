module

public import BHP9CircleOrbit
public import BHP9GridPaths

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic

public section

/- The required derivative has the unnormalised scale R - R⁻¹. -/
noncomputable section
namespace BHP9.Packing
open scoped ComplexConjugate

private theorem phase_speed (w : ℝ) :
    HasStrictDerivAt (fun t => phase (w*t)) ((w : ℂ) * Complex.I) 0 := by
  have h : HasStrictDerivAt (fun x : ℝ => (x : ℂ)) 1 0 := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasStrictDerivAt (x := (0 : ℝ)))
  have k := ((HasStrictDerivAt.const_mul (w : ℂ) h).mul_const Complex.I).cexp
  simpa only [phase,Complex.ofReal_mul,Complex.ofReal_zero,mul_zero,zero_mul,
    Complex.exp_zero,one_mul,mul_one] using k

private theorem speed_read (a : ℝ) :
    ((2*(phase a).im : ℝ) : ℂ) * Complex.I = phase a - phase (-a) := by
  rw [phase_neg]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring

namespace Orbit
variable {G J : Type} [Group G] [Fintype J] [DecidableEq J]
    {A : G →* Matrix J J ℂ} {g : G} (s : Orbit A g)

theorem forward : s.spin s.angle = A g := by
  have e := s.generator 0
  rw [s.start,mul_one,add_zero] at e
  exact e.symm

theorem backward : s.spin (-s.angle) = A (g⁻¹) := by
  have e := s.generator (-s.angle)
  rw [add_neg_cancel,s.start] at e
  calc
    _ = A (g⁻¹) * (A g * s.spin (-s.angle)) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    _ = _ := by rw [e,mul_one]

theorem entry_speed (i j : J) :
    HasStrictDerivAt (fun t => s.spin ((2*(phase s.angle).im)*t) i j)
      ((A g - A (g⁻¹)) i j) 0 := by
  let w := 2*(phase s.angle).im
  let z := phase s.angle - phase (-s.angle)
  have up : HasStrictDerivAt (fun t => phase (w*t)) z 0 := by
    have h := phase_speed w
    rw [show (w : ℂ) * Complex.I = z from speed_read s.angle] at h
    exact h
  have dn : HasStrictDerivAt (fun t => phase (-(w*t))) (-z) 0 := by
    have h := phase_speed (-w)
    simp only [neg_mul, Complex.ofReal_neg,
      show (w : ℂ) * Complex.I = z from speed_read s.angle] at h
    exact h
  have a : HasStrictDerivAt (fun _ : ℝ => s.fixed i j) 0 0 :=
    hasStrictDerivAt_const (c := s.fixed i j) (x := (0 : ℝ))
  have d := (a.add (up.mul_const (s.pos i j))).add (dn.mul_const (s.neg i j))
  have t : (A g - A (g⁻¹)) i j = 0 + z * s.pos i j + -z * s.neg i j := by
    rw [← s.forward, ← s.backward]
    change (s.fixed i j + phase s.angle * s.pos i j + phase (-s.angle) * s.neg i j) -
      (s.fixed i j + phase (-s.angle) * s.pos i j + phase (- -s.angle) * s.neg i j) = _
    rw [neg_neg]
    unfold z
    ring
  rw [t]
  exact d

variable [TopologicalSpace G] [CompactSpace G]

include s in
theorem velocity (ca : ∀ i j, Continuous fun x => A x i j)
    (inj : Function.Injective A) : Velocity A (A g - A (g⁻¹)) := by
  let γ (t : ℝ) := Classical.choose (s.present ca ((2*(phase s.angle).im)*t))
  have lift (t : ℝ) : A (γ t) = s.spin ((2*(phase s.angle).im)*t) :=
    Classical.choose_spec (s.present ca ((2*(phase s.angle).im)*t))
  refine ⟨γ,inj ?_,fun i j => ?_⟩
  · rw [lift,mul_zero,s.start,map_one]
  · simp only [lift]
    exact s.entry_speed i j

end Orbit
end BHP9.Packing
end
