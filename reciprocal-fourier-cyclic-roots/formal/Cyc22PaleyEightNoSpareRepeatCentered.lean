module

public import Cyc22PaleyEightNoSpareRepeatFourth

public section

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

namespace Repeated

open FiveCut FourCut

/-- The sign has already been chosen in the ordered word y. -/
theorem cube_translate (y : Row F) :
    (datum y).u = (moments y).u - 3*mean y*(moments y).q + 8*(mean y)^3 := by
  have h : 4*mean y = mass y := mul_div_cancel₀ _ (by decide : (4:F) ≠ 0)
  rw [mass,Fin.sum_univ_four] at h
  simp only [centered,Fin.sum_univ_four]
  linear_combination -3*(mean y)^2*h

/-- Sum of the squares of the three fixed labels. -/
abbrev sq (m : CentralFold.TripleJets.Labels) := (m 0)^2+(m 1)^2+(m 2)^2
/-- Sum of the cubes of the three fixed labels. -/
abbrev cu (m : CentralFold.TripleJets.Labels) := (m 0)^3+(m 1)^3+(m 2)^3
/-- Linear coefficient formed from the total and the quadratic power sum. -/
abbrev c₁ (m : CentralFold.TripleJets.Labels) := 3*(center3 m)^2-6*sq m
/-- Constant coefficient formed from the first three power sums. -/
abbrev c₀ (m : CentralFold.TripleJets.Labels) := 8*cu m-6*center3 m*sq m+(center3 m)^3

theorem border_cube (m : CentralFold.TripleJets.Labels) (x : F) :
    8*(datum (border m x)).u =
      3*x^3-3*center3 m*x^2+c₁ m*x+c₀ m := by
  let s := mean (border m x)
  let a := center3 m+x
  have e : 4*s = a := by
    change 4*(mass (border m x)/4) = a
    rw [mul_div_cancel₀ _ (by decide : (4:F) ≠ 0),mass,Fin.sum_univ_four]; rfl
  have p : (moments (border m x)).q = sq m+x^2 := by
    simp only [Fin.sum_univ_four]; rfl
  have q : (moments (border m x)).u = cu m+x^3 := by
    simp only [Fin.sum_univ_four]; rfl
  rw [cube_translate,p,q]
  change 8*(cu m+x^3-3*s*(sq m+x^2)+8*s^3) = _
  dsimp only [a] at e
  unfold c₁ c₀
  linear_combination ((4*s)^2+4*s*(center3 m+x)+(center3 m+x)^2-6*(sq m+x^2))*e

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
