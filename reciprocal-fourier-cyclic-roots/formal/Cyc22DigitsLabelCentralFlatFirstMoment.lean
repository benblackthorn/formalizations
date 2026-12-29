module

public import Cyc22DigitsLabelCentralFlatOrbitHole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Integer row paired against the residue coordinate. -/
abbrev keyMoment := pairWith (fun i : F => i)

theorem drift_first (C : Keys) (x : F) :
    keyMoment (drift C x) = (∑ i ∈ C, i) - (C.card : F) := by
  have h (a : F) : a*x-(1+a*(x-1)) = a-1 := by ring
  simp only [keyMoment,pair_drift,h,Finset.sum_sub_distrib,Finset.sum_const,nsmul_one]

theorem stencil_first {x : F} (hx : Ordinary x) (C : Keys) :
    keyMoment (stencil C x) = -2*((∑ i ∈ C, i) - (C.card : F)) := by
  have he : stencil C x = -(drift C x + drift C x) := by
    funext i
    rw [interior hx,Pi.neg_apply,Pi.add_apply]
    ring
  rw [he,map_neg,map_add,drift_first]
  ring

theorem second_first : keyMoment secondThreshold = -2 := by
  rw [keyMoment,secondThreshold,blankThreshold,map_add,map_sub,pair_spot,pair_spot]
  ring

/-- Exclusion of both zero and the doubled threshold as stencil values. -/
abbrev BothHoleTones (C : Keys) (x : F) :=
  ¬(stencil C x = 0 ∨ stencil C x = secondThreshold)

theorem hole_tones_of_sum {x : F} (hx : Ordinary x) {C : Keys}
    (h₀ : (∑ i ∈ C, i) ≠ (C.card : F))
    (h₁ : (∑ i ∈ C, i) ≠ (C.card : F)+1) : BothHoleTones C x := by
  have h := stencil_first hx C
  have h₂ : (-2 : F) ≠ 0 := by decide
  rintro (e|e)
  · rw [e,map_zero] at h
    exact mul_ne_zero h₂ (sub_ne_zero.mpr h₀) h.symm
  · rw [e,second_first] at h
    have he := mul_left_cancel₀ h₂ ((mul_one _).trans h)
    apply h₁
    rw [add_comm,he,sub_add_cancel]

theorem punctured_tones {x : F} (hx : Ordinary x) : BothHoleTones punctured x := by
  have hp := drift_first squares11 x
  rw [puncture_drift,drift_first] at hp
  have he : (∑ i ∈ punctured, i) - (punctured.card : F) = -5 := by
    rw [hp,squares11,colour_sum,colour_size]; decide
  have h₀ : (∑ i ∈ punctured, i) ≠ (punctured.card : F) := by
    intro h
    rw [h,sub_self] at he
    exact (by decide : (0 : F) ≠ -5) he
  apply hole_tones_of_sum hx h₀
  intro h
  rw [h,add_sub_cancel_left] at he
  exact (by decide : (1 : F) ≠ -5) he

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
