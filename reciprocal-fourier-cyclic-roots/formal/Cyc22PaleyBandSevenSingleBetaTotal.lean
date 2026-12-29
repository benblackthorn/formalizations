module

public import Cyc22PaleyBandSevenSingleBetaBoth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Reciprocal

theorem complete_sum (f : Signal) :
    (∑ x : F, f x) = f 0 + (f 1 + f (-1)) + (f 2 + f (-2)) +
      (f 3 + f (-3)) + (f 4 + f (-4)) + (f 5 + f (-5)) := by
  have hu : (Finset.range 11).image (fun n : ℕ => (n : F)) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    exact fun x => Finset.mem_image.mpr
      ⟨x.val,Finset.mem_range.mpr (ZMod.val_lt x),ZMod.natCast_zmod_val x⟩
  have hi : Set.InjOn (fun n : ℕ => (n : F)) (Finset.range 11) := by
    intro i hi j hj he
    change (i : F) = (j : F) at he
    rw [← digit_val (Finset.mem_range.mp hi),← digit_val (Finset.mem_range.mp hj),he]
  rw [← hu,Finset.sum_image hi,Finset.sum_range_succ _ 10,
    Finset.sum_range_succ _ 9,Finset.sum_range_succ _ 8,Finset.sum_range_succ _ 7,
    Finset.sum_range_succ _ 6,Finset.sum_range_succ _ 5,Finset.sum_range_succ _ 4,
    Finset.sum_range_succ _ 3,Finset.sum_range_succ _ 2,Finset.sum_range_succ _ 1,
    Finset.sum_range_succ _ 0,Finset.sum_range_zero,zero_add]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 = _
  have hp : (11 : F) = 0 := by decide
  rw [show (6:F) = -5 by linear_combination hp,
    show (7:F) = -4 by linear_combination hp,show (8:F) = -3 by linear_combination hp,
    show (9:F) = -2 by linear_combination hp,show (10:F) = -1 by linear_combination hp]
  ring

theorem mean_zero (q : C22ProjectiveRoot) {K : Keys} {A : Signal}
    (hk : 0 ∉ K) (h : Within K A) : (∑ x : F, ft q A x) = 0 := by
  simp only [within_ft q h]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hmem => ?_
  have hn : k ≠ 0 := fun he => hk (he ▸ hmem)
  rw [← Finset.mul_sum,capWave_sum q hn,mul_zero]

theorem adjacent_sum (q : C22ProjectiveRoot) {s : F} {A : Signal}
    (hs : s ≠ 0) (h : Within (orbit s) A) (h₀ : Initial (ft q A)) :
    (ft q A 3 + ft q A (-3)) + (ft q A 4 + ft q A (-4)) = 0 := by
  obtain ⟨h₃,hn,h₄,hm⟩ := both_sides (spin_initial s h₀) (spin_step q hs h)
  have hp : (11 : F) = 0 := by decide
  rw [reflected_sum q h₃ hn,reflected_sum q h₄ hm,
    show (2:F)*3 = -5 by linear_combination hp,
    show (2:F)*4 = -3 by linear_combination hp,beta_neg,beta_neg,← mul_assoc]
  exact balance q hs

end Reciprocal

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
