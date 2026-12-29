module

public import Cyc22PaleyEightNoSpareFourCoordinates

import Mathlib.Algebra.BigOperators.Ring.Finset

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

namespace Chart

variable (k : Chart) (q : C22ProjectiveRoot)

/-- Transport a physical row vector to normalized row coordinates. -/
abbrev pull (A : Signal) : Signal :=
  fun x => capWave q (k.u*k.row x) * A (k.row x)

/-- Signal pulled back from the row chart and adjusted by a column phase. -/
abbrev push (B : Signal) : Signal :=
  fun l => capWave q (-(k.u*l)) * B (k.row.symm l)

theorem pull_push (B : Signal) : k.pull q (k.push q B) = B := by
  funext x
  simp only [pull,push,k.row.symm_apply_apply,← mul_assoc,
    ← capWave_add,add_neg_cancel,capWave_zero,one_mul]

theorem push_pull (A : Signal) : k.push q (k.pull q A) = A := by
  funext x
  simp only [pull,push,k.row.apply_symm_apply,← mul_assoc,
    ← capWave_add,neg_add_cancel,capWave_zero,one_mul]

theorem pull_injective : Function.Injective (k.pull q) := by
  intro A B h
  rw [← k.push_pull q A,← k.push_pull q B,h]

theorem pull_zero : k.pull q 0 = 0 := by
  funext x
  exact mul_zero _

theorem pull_sum (A B : Signal) : k.pull q (A+B) = k.pull q A + k.pull q B := by
  funext x
  simp only [pull,Pi.add_apply,mul_add]

theorem pull_diff (A B : Signal) : k.pull q (A-B) = k.pull q A - k.pull q B := by
  funext x
  simp only [pull,Pi.sub_apply,mul_sub]

theorem phase (x v : F) :
    k.u*k.row x+v*x = -(v/k.a*k.m) + k.col v*k.row x := by
  rw [row_at,col_at]
  linear_combination -x * div_mul_cancel₀ v k.unit

/-- The frequency readback is on the same q, with the residual phase
from the row origin. Neither carrier is conjugated. -/
theorem pull_ft (A : Signal) (v : F) :
    ft q (k.pull q A) v = capWave q (-(v/k.a*k.m)) * ft q A (k.col v) := by
  rw [ft_wave,ft_wave,← k.row.sum_comp
    (fun x => A x * capWave q (k.col v*x)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change capWave q (k.u*k.row x) * A (k.row x) * capWave q (v*x) = _
  rw [mul_right_comm,← capWave_add,k.phase,capWave_add]
  ring

end Chart

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
