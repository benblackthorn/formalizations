module

public import Cyc22DigitsLabelCentralFlatJetDuoFourthParts
import Mathlib.Algebra.BigOperators.Ring.Finset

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

theorem bracket_four (s a d w j D X Z U V : F) (ha : a+d = 10) :
    aperture (driftFour s a d w j D X Z U V) = driftFourth a d (s^2) D X Z U V := by
  calc
    _ = (160*aperture (fun x => (s+x)^4))*D^4+
        (120*aperture (fun x => (s+x)^2*squareArc (-s) a x))*D^2*X+
        (120*aperture (fun x => (s+x)^2*squareArc s d x))*D^2*Z+
        (-96*aperture (fun x => (s+x)*cubeArc (-s) a w x))*D*U+
        (96*aperture (fun x => (s+x)*cubeArc s d j x))*D*V+
        (6*aperture (fun x => squareArc (-s) a x*squareArc (-s) a x))*X^2+
        (6*aperture (fun x => squareArc s d x*squareArc s d x))*Z^2+
        (15*aperture (fun x => squareArc (-s) a x*squareArc s d x))*X*Z := by
      simp only [aperture,lens,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,
        driftFour,fourthTest]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [bracket_power,bracket_square_left,bracket_square_right,bracket_cube_left,
        bracket_cube_right,bracket_pure,bracket_pure,bracket_pair s a d ha]
      unfold driftFourth
      ring

theorem bracket_system (s a d w j D X Z U V : F) (ha : a+d = 10)
    (he : aperture (driftTwo s a d D X Z) = 0)
    (hf : aperture (driftThree s a d w j D X Z U V) = 0)
    (hg : aperture (driftFour s a d w j D X Z U V) = 0) :
    DriftJets a d (s^2) D X Z U V := by
  rw [bracket_two] at he
  rw [bracket_three] at hf
  rw [bracket_four s a d w j D X Z U V ha] at hg
  have hs : X+Z = -D^2 := by
    have hu := (mul_eq_zero.mp he).resolve_left (by decide)
    rw [add_assoc] at hu
    exact eq_neg_of_add_eq_zero_right hu
  refine ⟨hs,?_,hg⟩
  intro hn
  have hz : s ≠ 0 := fun e => hn (by rw [e]; decide)
  have hp := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (by decide : (2 : F) ≠ 0) hz)
  have hk : Z = -D^2-X := eq_sub_iff_add_eq.mpr ((add_comm Z X).trans hs)
  apply sub_eq_zero.mp
  rw [hk]
  calc
    _ = (U+V)-10*D*X-5*D^3 := by ring
    _ = 0 := hp

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
