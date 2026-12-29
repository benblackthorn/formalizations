module

public import Cyc22PaleyEightNoSpareThreeFactor

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic renaming H → cut3

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace ThreeCut

open FiveCut FourCut

variable {b c r d s e f : F}

/-- Stored in descending degrees 9,8,7,6,5,4 after the common
leading term and the missing degree ten. -/
structure Recurrence (b c r d s e f : F) : Prop where
  ninth : e+2*b = 0
  eighth : f+(c+r) = 0
  seventh : b^2+d+s+2*b*e = 0
  sixth : b*(c+r)+e*(c+r)+2*b*f = 0
  fifth : b*(d+s)+c*r+e*(b^2+d+s)+f*(c+r) = 0
  fourth : c*s+r*d+e*b*(c+r)+f*(b^2+d+s) = 0

theorem degrees (h : ∀ t, cut3 e f t *
    (cut4 0 b c d t * cut4 0 b r s t) = 0) :
    Recurrence b c r d s e f := by
  have z := compare9 (e+2*b) (f+(c+r)) (b^2+d+s+2*b*e)
    (b*(c+r)+e*(c+r)+2*b*f) (b*(d+s)+c*r+e*(b^2+d+s)+f*(c+r))
    (c*s+r*d+e*b*(c+r)+f*(b^2+d+s))
    (d*s+e*(b*(d+s)+c*r)+f*b*(c+r)) (e*(c*s+r*d)+f*(b*(d+s)+c*r))
    (e*d*s+f*(c*s+r*d)) (f*d*s) (by
      intro x
      have k := h x
      unfold cut3 cut4 at k
      linear_combination k)
  exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1⟩

theorem Recurrence.beginning (h : Recurrence b c r d s e f)
    (n : e ≠ 0) (p : 1+e+f = 0) :
    b = 6 ∧ e = -1 ∧ f = 0 ∧ r = -c := by
  have l : b ≠ 0 := by
    intro u
    apply n
    simpa only [u,mul_zero,add_zero] using h.ninth
  have m : c+r = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:F) ≠ 0) l)
    linear_combination (c+r)*h.ninth + 2*b*h.eighth - h.sixth
  have a : f = 0 := by linear_combination h.eighth - m
  have v : e = -1 := by linear_combination p - a
  refine ⟨?_,v,a,eq_neg_of_add_eq_zero_right m⟩
  apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
  linear_combination h.ninth - v - (by decide : (11:F) = 0)

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
