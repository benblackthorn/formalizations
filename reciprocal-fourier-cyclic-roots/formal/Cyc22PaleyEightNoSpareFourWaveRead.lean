module

public import Cyc22PaleyEightNoSpareFourWave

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

namespace FourCut

theorem skew_zeros (q : C22ProjectiveRoot) (r : F) :
    Zeros (holes r)ᶜ (ft q (skew q r)) := by
  intro v hv
  have e := Finset.mem_compl.mp hv
  simp only [holes,Finset.mem_insert,Finset.mem_singleton,not_or] at e
  have lose {k : F} (a : v ≠ -k) : k+v ≠ 0 := by
    intro x
    apply a
    linear_combination x
  have first {k : F} (a : v ≠ k) : -k+v ≠ 0 := by
    intro x
    apply a
    linear_combination x
  rw [skew_ft,ite_eq_right (lose e.2.1),ite_eq_right (first e.1),
    ite_eq_right (lose e.2.2.2),ite_eq_right (first e.2.2.1)]
  ring

theorem skew_not_zero (q : C22ProjectiveRoot) {r : F} (hr : r ≠ 0) :
    skew q r ≠ 0 := by
  have a : 3*r+3*r ≠ 0 := by
    rw [show 3*r+3*r = 6*r by ring]
    exact mul_ne_zero (by decide : (6:F) ≠ 0) hr
  have b : 5*r+3*r ≠ 0 := by
    rw [show 5*r+3*r = 8*r by ring]
    exact mul_ne_zero (by decide : (8:F) ≠ 0) hr
  have c : -(5*r)+3*r ≠ 0 := by
    rw [show -(5*r)+3*r = -2*r by ring]
    exact mul_ne_zero (by decide : (-2:F) ≠ 0) hr
  have z : ft q (skew q r) (3*r) = sine q (5*r) * (-11) := by
    rw [skew_ft,ite_eq_right a,ite_eq_left (neg_add_cancel _),ite_eq_right b,ite_eq_right c]
    ring
  intro h
  have t : ft q (skew q r) (3*r) = 0 := by simp [ft_wave,h]
  exact mul_ne_zero (sine_live q (mul_ne_zero (by decide : (5:F) ≠ 0) hr))
    (by norm_num : (-11:ℂ) ≠ 0) (z.symm.trans t)

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
