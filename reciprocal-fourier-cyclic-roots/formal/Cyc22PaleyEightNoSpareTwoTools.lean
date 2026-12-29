module

public import Cyc22PaleyEightNoSpareTwoCancel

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

namespace TwoCut

open FiveCut FourCut

/-- Quadratic expression for a pair together with the pole parameter. -/
abbrev pairQ (H a b : F) := 3*a^2-2*a*b+3*b^2+8*H
/-- Cubic pair expression using the squared gap and pole parameter. -/
abbrev pairU (H a b : F) := (a+b)*((a-b)^2-4*H)

theorem read_q (h a b : F) : 4*(datum (pairWord h a b)).q = pairQ (h^2) a b := by
  rw [four_center,pair_mass]
  simp only [Fin.sum_univ_four]
  change 4*((-h)^2+h^2+a^2+b^2)-(a+b)^2 = _
  unfold pairQ
  ring

theorem read_u (h a b : F) : 8*(datum (pairWord h a b)).u = 3*pairU (h^2) a b := by
  have c : mean (pairWord h a b) = (a+b)/4 := by rw [Seven.Exterior.mean,pair_mass]
  simp only [centered,c,Fin.sum_univ_four]
  change 8*((-h-(a+b)/4)^3+(h-(a+b)/4)^3+(a-(a+b)/4)^3+(b-(a+b)/4)^3) = _
  generalize he : (a+b)/4 = z
  have k : a+b = 4*z := by rw [← he,mul_div_cancel₀ _ (by decide : (4:F) ≠ 0)]
  have v : b = 4*z-a := by linear_combination k
  rw [v]
  unfold pairU
  ring

/-- Difference of the two sums of paired residues. -/
abbrev degreeOne (t a b c : F) := a+b-(c+t)
/-- Difference of quadratic forms for the two pairs. -/
abbrev degreeTwo (H t a b c : F) := pairQ H a b - pairQ H c t
/-- Difference of cubic forms for the two pairs. -/
abbrev degreeThree (H t a b c : F) := pairU H a b - pairU H c t
/-- Scaled difference of the products of quadratic and cubic pair forms. -/
abbrev degreeFive (H t a b c : F) :=
  9*(pairQ H a b * pairU H a b - pairQ H c t * pairU H c t) +
  28*(pairU H a b * pairQ H c t - pairQ H a b * pairU H c t)

/-- Third symmetric sum of the three variable residues. -/
abbrev s₃ (a b c : F) := a*b*c

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
