module

public import Cyc22DigitsLabelCentralFlatJetDuoDrift
import Mathlib.Tactic.IntervalCases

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

variable {x z U V : F}

/-- Ratio with quadratic numerator and denominator eighteen. -/
abbrev axialValue (z : F) := fastRatio (89+140*z+86*z^2) 18

theorem axial_roots (z : F) :
    Shape z (axialValue z) →
    (z = 1 ∧ axialValue z = 1) ∨ (z = 4 ∧ axialValue z = 8) := by
  have hl := ZMod.val_lt z
  rw [← ZMod.natCast_zmod_val z]
  generalize z.val = n at hl ⊢
  interval_cases n <;> decide

theorem axial_force (h : DriftJets 8 2 0 1 x z U V) :
    V = axialValue z := by
  have hs : x = -1-z := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [one_pow] using h.sum
  have hk : (89+140*z+86*z^2)-V*18 = 0 := by
    calc
      _ = driftFourth 8 2 0 1 x z U V := by rw [hs]; unfold driftFourth; ring
      _ = 0 := h.last
  apply mul_right_cancel₀ (by decide : (18 : F) ≠ 0)
  exact (sub_eq_zero.mp hk).symm.trans
    (fast_right (by decide : (18 : F) ≠ 0) _).symm

theorem axial_read (h : DriftJets 8 2 0 1 x z U V) (hz : Shape z V) :
    (x = 9 ∧ z = 1 ∧ V = 1) ∨ (x = 6 ∧ z = 4 ∧ V = 8) := by
  have hs : x = -1-z := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [one_pow] using h.sum
  rw [axial_force h] at hz ⊢
  rcases axial_roots z hz with ⟨e,f⟩|⟨e,f⟩
  · exact .inl ⟨by rw [hs,e]; decide,e,f⟩
  exact .inr ⟨by rw [hs,e]; decide,e,f⟩

/-- Swapping these two axial equations is not an exchange
of the physical root or of the minority triple. -/
theorem axial_turn (h : DriftJets 2 8 0 1 x z U V) :
    DriftJets 8 2 0 1 z x (-V) (-U) := by
  refine ⟨(add_comm z x).trans h.sum,fun hn => False.elim (hn rfl),?_⟩
  calc
    _ = driftFourth 2 8 0 1 x z U V := by unfold driftFourth; ring
    _ = _ := h.last

theorem axial_flipped (h : DriftJets 2 8 0 1 x z U V) (hx : Shape x U) :
    (z = 9 ∧ x = 1 ∧ U = -1) ∨ (z = 6 ∧ x = 4 ∧ U = -8) := by
  rcases axial_read (axial_turn h) hx.flip with ⟨e,f,g⟩|⟨e,f,g⟩
  · exact .inl ⟨e,f,neg_eq_iff_eq_neg.mp g⟩
  exact .inr ⟨e,f,neg_eq_iff_eq_neg.mp g⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
