module

public import Cyc22SevenPhysical
public import Cyc22PaleyFourRecover
import Mathlib.Data.Finset.Insert
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Function supported at a single position with the specified value. -/
@[expose] def fourPulse :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.point

theorem four_pulse_ft (q : C22ProjectiveRoot) (w r : F) (c : ℂ) :
    ft q (fourPulse w c) r = c * capWave q (r*w) := by
  rw [ft_wave,Finset.sum_eq_single w]
  · rw [fourPulse,SevenOne.point,ite_eq_left rfl]
  · intro x _ hx
    rw [fourPulse,SevenOne.point,ite_eq_right hx,zero_mul]
  · exact fun hn => (hn (Finset.mem_univ w)).elim

/-- Sum of two weighted pulses at the displaced positions. -/
@[expose] def fourA (q : C22ProjectiveRoot) (z w : F) (i : Fin 5) (c d : ℂ) : Signal :=
  fourPulse (w+fourRay i) (2*capWave q (-(z*fourRay i))) +
    fourPulse (w-fourRay i) (2*capWave q (z*fourRay i)) - fourPulse w (c+d)

theorem four_A_within (q : C22ProjectiveRoot) (z w : F) (i : Fin 5) (c d : ℂ) :
    Within (fourTriple w i) (fourA q z w i c d) := by
  intro x hx
  by_contra hn
  simp only [fourTriple,fourWings,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  apply hx
  simp only [fourA,fourPulse,SevenOne.point,Pi.sub_apply,Pi.add_apply,ite_eq_right hn.1,
      ite_eq_right hn.2.1,
    ite_eq_right hn.2.2,zero_add,sub_self]

theorem four_A_ne (q : C22ProjectiveRoot) (z w : F) (i : Fin 5) (c d : ℂ) :
    fourA q z w i c d ≠ 0 := by
  intro h
  have ht := congrFun h (w+fourRay i)
  have hn : w+fourRay i ≠ w :=
    fun e => four_ray_ne i (add_left_cancel (e.trans (add_zero w).symm))
  simp only [fourA,fourPulse,SevenOne.point,Pi.sub_apply,Pi.add_apply,ite_true,ite_eq_right hn,
    ite_eq_right (four_separate w i),add_zero,sub_zero,Pi.zero_apply] at ht
  exact mul_ne_zero (show (2 : ℂ) ≠ 0 from two_ne_zero) (capWave_ne q _) ht

theorem four_B_within (w : F) (d : ℂ) : Within {w} (fourPulse w d) := by
  intro x hx
  apply Finset.mem_singleton.mpr
  by_contra hn
  exact hx (ite_eq_right hn)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
