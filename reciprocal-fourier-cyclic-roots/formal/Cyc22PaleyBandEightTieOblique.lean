module

public import Cyc22PaleyBandEightTieRatio

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

variable {p b s a v w r f g k : F}

theorem nine_contradiction (d : TopFive p b s a v w r f g)
    (h : Residues s a v w r f g k) (hp : p ≠ 0) (hs : s ≠ 0)
    (hw : w = -4*b) (h₅ : s^2 = 5*p) (hm : 6*k+s^2-5*p = 0) : False := by
  have hk : k = 0 := by
    apply mul_left_cancel₀ (show (6:F) ≠ 0 by decide)
    linear_combination hm - h₅
  have hr : r = 0 := by linear_combination h.cubic - s*hk
  have ha : a = 2*p := by
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
    linear_combination d.six + h₅
  have hv : s*v = 2*b := by
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
    have char11 : (11 : F) = 0 := by decide
    linear_combination d.five + 2*hw - b*char11
  have hf : f = 2*v^2 := by
    apply mul_left_cancel₀ hs
    linear_combination -h.line + (a+k)*hr - v*hw - 2*v*hv
  apply squares_separate hp v
  apply mul_left_cancel₀ (show (3:F) ≠ 0 by decide)
  linear_combination d.four - 2*hf - (a+2*p)*ha + 2*s*hr

theorem zero_product (d : TopFive p b s a v w r f g)
    (h : Residues s a v w r f g k) (n : NewtonZero p b s a v w r)
    (m : Mode b p w k) (hp : p ≠ 0) : b = 0 := by
  by_contra hb
  have hs := nonzero_center d m hb
  have hm := row_center_relation d h n hs
  have ht := mixed_relation d h hm
  have hz : (11:F) = 0 := by decide
  rcases m with hw|hw|⟨hw,hk⟩ <;> rw [hw] at ht
  · refine nine_contradiction d h hp hs hw ?_ hm
    apply mul_left_cancel₀ (mul_ne_zero (show (-19:F) ≠ 0 by decide) hb)
    linear_combination ht + 6*p*b*hz
  · apply mul_ne_zero (mul_ne_zero (show (-13:F) ≠ 0 by decide) hb) hp
    linear_combination ht - b*s^2*hz
  · apply mul_ne_zero (mul_ne_zero (show (348:F) ≠ 0 by decide) hb) hp
    linear_combination ht + 9*b*hm - 54*b*hk

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
