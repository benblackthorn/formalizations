module

public import Cyc22PaleyEightNoSpareRepeatOmission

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

variable {Q : Keys} {z w : F} {t v : Quartet}

theorem Omit.first (i : Omit Q z t) :
    4*phase t = z - moment Q 1 := by
  rw [phase,Seven.Exterior.mean,mul_div_cancel₀ _ (by decide : (4:F) ≠ 0),opposite_slots,mass]
  simp only [Pi.neg_apply,Finset.sum_neg_distrib]
  have m := i.raw 1
  simp only [pow_one] at m
  linear_combination m

theorem Omit.diff (i : Omit Q z t) (j : Omit Q w v) (d : z ≠ w) :
    phase t ≠ phase v := by
  intro u
  have f := i.first
  rw [u,j.first] at f
  apply d
  linear_combination -f

theorem Omit.second (i : Omit Q z t) :
    (moments (slots (opposite t))).q = moment Q 2 - z^2 := by
  rw [opposite_slots,i.raw 2]
  simp only [Pi.neg_apply,neg_sq,add_sub_cancel_right]

theorem Omit.square (i : Omit Q z t) :
    Repeated.square t = moment Q 2 - z^2 - 4*(phase t)^2 := by
  have v : 4*phase t = mass (slots (opposite t)) :=
    mul_div_cancel₀ _ (by decide : (4:F) ≠ 0)
  apply mul_left_cancel₀ (by decide : (4:F) ≠ 0)
  rw [Repeated.square,FiveCut.profile,four_center,i.second,← v]
  ring

theorem Omit.cube (i : Omit Q z t) :
    Repeated.cube t = -moment Q 3 + z^3 -
      3*phase t*(moment Q 2-z^2) + 8*(phase t)^3 := by
  have v : (moments (slots (opposite t))).u = -moment Q 3 + z^3 := by
    rw [opposite_slots,i.raw 3]
    simp only [Pi.neg_apply,Fin.sum_univ_four]
    ring
  rw [Repeated.cube,FiveCut.profile,cube_translate,v,i.second,phase]

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
