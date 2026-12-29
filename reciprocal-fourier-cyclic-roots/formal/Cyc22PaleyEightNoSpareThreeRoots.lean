module

public import Cyc22PaleyEightNoSpareThreeDegrees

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

namespace ThreeCut

open FiveCut FourCut

theorem forced {b c r d s e f : F} (h : Recurrence b c r d s e f)
    (n : e ≠ 0) (p : 1+e+f = 0) :
    b = 6 ∧ r = -c ∧ d = 10 ∧ s = 10 ∧ (c = 3 ∨ c = -3) := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h.beginning n p
  have u : d+s = 9 := by
    linear_combination h.seventh - 3*(by decide : (11:F) = 0)
  have v : c^2 = 9 := by
    linear_combination 5*u - h.fifth
  have cn : c ≠ 0 := by
    intro t
    rw [t] at v
    exact (by decide : (0:F)^2 ≠ 9) v
  have w : s = d := by
    apply mul_left_cancel₀ cn
    linear_combination h.fourth
  have z : d = 10 := by
    apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
    linear_combination u - w - (by decide : (11:F) = 0)
  have a : (c-3)*(c- -3) = 0 := by linear_combination v
  exact ⟨rfl,rfl,z,w.trans z,(mul_eq_zero.mp a).imp sub_eq_zero.mp sub_eq_zero.mp⟩

/-- Reference four-set at negative two, three, four and negative five. -/
abbrev R : Keys := {-2,3,4,-5}
/-- Negation of the reference four-set. -/
abbrev backwards : Keys := {2,-3,-4,5}

theorem row_shape : FourRoots R 0 6 3 10 := by
  intro t
  have z : cut4 0 6 3 10 t = (t- -2)*(t-3)*(t-4)*(t- -5) := by
    unfold cut4
    linear_combination (3*t^2-t-10)*(by decide : (11:F) = 0)
  rw [z]
  simp only [R,Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,or_assoc]

theorem back_shape : FourRoots backwards 0 6 (-3) 10 := by
  intro t
  have z : cut4 0 6 (-3) 10 t = (t-2)*(t- -3)*(t- -4)*(t-5) := by
    unfold cut4
    linear_combination (3*t^2+t-10)*(by decide : (11:F) = 0)
  rw [z]
  simp only [backwards,Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,or_assoc]

theorem same_roots {X Y : Keys} {b c d : F} (a : FourRoots X 0 b c d)
    (b' : FourRoots Y 0 b c d) : X = Y :=
  Finset.ext fun t => (a t).trans (b' t).symm

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
