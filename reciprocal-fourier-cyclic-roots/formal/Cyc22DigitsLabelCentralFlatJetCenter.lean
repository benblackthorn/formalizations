module

public import Cyc22DigitsLabelCentralFlatJetIntegral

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

variable {R : Type*} [CommRing R]

/-- Sum of the three vector coordinates. -/
abbrev total (x : Vec R) := x 0 + x 1 + x 2
/-- Sum of the nth powers of the three coordinates. -/
abbrev pw (x : Vec R) (n : ℕ) := x 0 ^ n + x 1 ^ n + x 2 ^ n
/-- Three-coordinate Vandermonde product. -/
abbrev vdm (x : Vec R) := (x 1-x 0)*(x 2-x 0)*(x 2-x 1)
/-- Mean of three field coordinates using the inverse of three. -/
abbrev mean (x : Labels) := 4 * total x
/-- Coordinate triple after subtraction of its mean. -/
abbrev centred (x : Labels) : Labels := fun i => x i - mean x
/-- Second power sum of the centered triple. -/
abbrev sqr (x : Labels) := pw (centred x) 2
/-- Third power sum of the centered triple. -/
abbrev cub (x : Labels) := pw (centred x) 3
/-- Three times the product of the two triple means. -/
abbrev phase (x z : Labels) := 3 * mean x * mean z

theorem mean_read (x : Labels) : 3*mean x = total x := by
  rw [mean,← mul_assoc,show (3 : F)*4 = 1 by decide,one_mul]

theorem centre_total (x : Labels) : total (centred x) = 0 := by
  calc
    _ = total x - 3*mean x := by unfold total centred; ring
    _ = 0 := by rw [mean_read,sub_self]

theorem vdm_centre (x : Labels) : vdm (centred x) = vdm x := by
  unfold vdm centred
  ring

theorem vdm_ne {x : Labels} (h : Clean x) : vdm x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.1.symm) (sub_ne_zero.mpr h.2.1.symm))
    (sub_ne_zero.mpr h.2.2.symm)

theorem total_neg (x : Labels) : total (-x) = -total x := by
  simp only [total,Pi.neg_apply]
  ring

theorem mean_neg (x : Labels) : mean (-x) = -mean x := by rw [mean,total_neg,mul_neg]

theorem centre_neg (x : Labels) : centred (-x) = -(centred x) := by
  funext i
  simp only [centred,Pi.neg_apply,mean_neg]
  ring

theorem sqr_neg (x : Labels) : sqr (-x) = sqr x := by
  rw [sqr,centre_neg,sqr]
  simp only [pw,Pi.neg_apply,neg_sq]

theorem cub_neg (x : Labels) : cub (-x) = -cub x := by
  rw [cub,centre_neg,cub]
  simp only [pw,Pi.neg_apply]
  ring

theorem vdm_neg (x : Labels) : vdm (-x) = -vdm x := by
  simp only [vdm,Pi.neg_apply]
  ring

/-- Zero-sum vector with two prescribed initial coordinates. -/
abbrev plane (a b : R) : Vec R := ![a,b,-(a+b)]

theorem plane_of_total {x : Vec R} (h : total x = 0) : x = plane (x 0) (x 1) := by
  have he : x 2 = -(x 0 + x 1) := eq_neg_of_add_eq_zero_right h
  funext i
  fin_cases i <;> simp [plane,he]

/-- Clear all denominators in the three Newton recurrences. -/
theorem newton_plane {x : Vec R} (h : total x = 0) :
    2*pw x 4 = (pw x 2)^2 ∧
    6*pw x 5 = 5*pw x 2*pw x 3 ∧
    12*pw x 6 = 3*(pw x 2)^3 + 4*(pw x 3)^2 := by
  rw [plane_of_total h]
  simp [plane,pw]
  constructor
  · ring
  constructor <;> ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
