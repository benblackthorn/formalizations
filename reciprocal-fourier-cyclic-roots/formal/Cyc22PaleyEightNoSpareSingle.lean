module

public import Cyc22PaleyEightNoSpareDifference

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

variable {q : C22ProjectiveRoot} {A B G H : Signal} {U V : Shore}

theorem sharp_transfer {r : ℂ} (hr : r ≠ 0) (ha : ∀ i, A i = r*G i)
    (hb : ∀ i, B i = r*H i) (w : Sharp q V G H) : Sharp q V A B := by
  have scaled (J K : Signal) (e : ∀ i, J i = r*K i) (x : F) :
      ft q J x = 0 ↔ ft q K x = 0 := by
    have p : ft q J x = r * ft q K x := by
      rw [ft_wave,ft_wave,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e,mul_assoc]
    rw [p,mul_eq_zero,or_iff_right hr]
  constructor
  · intro x
    refine (scaled (A+B) (G+H) ?_ x).trans (w.1 x)
    intro i
    rw [Pi.add_apply,Pi.add_apply,ha,hb,mul_add]
  intro x
  refine (scaled (A-B) (G-H) ?_ x).trans (w.2 x)
  intro i
  rw [Pi.sub_apply,Pi.sub_apply,ha,hb,mul_sub]

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
