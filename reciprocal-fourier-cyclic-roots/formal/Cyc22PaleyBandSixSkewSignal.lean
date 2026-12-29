module

public import Cyc22PaleyBandSixQuartic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Skew

variable (q : C22ProjectiveRoot) (z k h d : F)

/-- Tip at the indexed multiple of the step. -/
@[expose] def node (j : F) (x : ℂ) := tip q z k (j*h) x

/-- Sum of nodes carrying the skew trace coefficients. -/
@[expose] def potential :=
  node q z k h 0 (a₀ q (h*d)) + node q z k h 1 (a₁ q (h*d)) +
  node q z k h 2 (a₂ q (h*d)) + node q z k h 3 (a₃ q (h*d)) + node q z k h 5 1

/-- Central tip with amplitude from the skew response at one. -/
@[expose] def spike := tip q z k 0 (response q (h*d) 1)

theorem node_wave (r j : F) (x : ℂ) :
    ft q (node q z k h j x) (k+r*d) = capWave q (r*d*z) * (x * rotor q (h*d) (r*j)) := by
  rw [node,tip_wave,show r*d*(j*h) = r*j*(h*d) by ring,rotor]

theorem potential_wave (r : F) :
    ft q (potential q z k h d) (k+r*d) = capWave q (r*d*z) * response q (h*d) r := by
  simp only [potential,ft_add,Pi.add_apply,node_wave,← mul_add]
  rw [spectrum]

theorem spike_wave (r : F) :
    ft q (spike q z k h d) (k+r*d) = capWave q (r*d*z) * response q (h*d) 1 :=
  centre_wave q z k (r*d) _

theorem potential_within : Within (arcs z h crest) (potential q z k h d) := by
  intro u hu
  by_contra hn
  have e (j : F) (hj : j ∈ crest) (x : ℂ) : node q z k h j x u = 0 := by
    have hne : u ≠ z+j*h := fun e => hn (e.symm ▸ arc_mem z h hj)
    exact ite_eq_right hne
  apply hu
  simp only [potential,Pi.add_apply,e 0 (by decide),e 1 (by decide),
    e 2 (by decide),e 3 (by decide),e 5 (by decide),add_zero]

theorem potential_live (hh : h ≠ 0) : potential q z k h d ≠ 0 := by
  intro he
  have e (j : F) (hj : (5 : F) ≠ j) (x : ℂ) :
      node q z k h j x (z+5*h) = 0 := by
    have hne : z+5*h ≠ z+j*h := fun h' => hj (affine_inj z hh h')
    exact ite_eq_right hne
  have ht := congrFun he (z+5*h)
  simp only [potential,Pi.add_apply,e 0 (by decide),e 1 (by decide),
    e 2 (by decide),e 3 (by decide),zero_add,Pi.zero_apply] at ht
  rw [node,tip,fourPulse,SevenOne.point,ite_eq_left rfl,one_mul] at ht
  exact capWave_ne q _ ht

end Skew

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
