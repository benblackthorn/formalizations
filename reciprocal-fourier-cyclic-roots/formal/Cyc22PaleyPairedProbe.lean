module

public import Cyc22PaleyShiftLadder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X C D : Keys} {y w h : F} {A B : Signal}

theorem pair_ft (q : C22ProjectiveRoot) (hn : y ≠ w)
    (hb : Within {y,w} B) (i : F) :
    ft q B i = B y * capWave q (i*y) + B w * capWave q (i*w) := by
  rw [ft_wave]
  have he : (∑ j ∈ ({y,w} : Keys), B j * capWave q (i*j)) =
      ∑ j : F, B j * capWave q (i*j) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    have hz : B j = 0 := by
      by_contra he
      exact hj (hb j he)
    rw [hz,zero_mul]
  rw [← he,Finset.sum_insert (show y ∉ ({w} : Keys) by simp [hn]),Finset.sum_singleton]

theorem pair_probe (q : C22ProjectiveRoot) (hn : y ≠ w)
    (hb : Within {y,w} B) (h x i : F) :
    probe q B h x i =
      B y * capWave q (h*y) * capWave q ((i-h)*(y-x)) +
      B w * capWave q (h*w) * capWave q ((i-h)*(w-x)) := by
  have he (j : F) :
      B j * capWave q (i*j) * capWave q ((h-i)*x) =
        B j * capWave q (h*j) * capWave q ((i-h)*(j-x)) := by
    rw [mul_assoc,mul_assoc,← capWave_add,← capWave_add]
    rw [show i*j+(h-i)*x = h*j+(i-h)*(j-x) by ring]
  rw [probe,pair_ft q hn hb,add_mul,he y,he w]

theorem one_term (q : C22ProjectiveRoot) (h x y : F) (a : ℂ) (C D : Keys) :
    (∑ i ∈ C, a * capWave q ((i-h)*(y-x))) -
    (∑ i ∈ D, a * capWave q ((i-h)*(y-x))) =
      a * signedWave q (recentre h C) (recentre h D) (y-x) := by
  have hi : Function.Injective (fun i : F => i-h) := by
    intro i j he
    simpa only [sub_add_cancel] using congrArg (fun k => k+h) he
  rw [signedWave,Legendre.Kary.Signed.C22PrimeNewton.spectrum,recentre,recentre,
    Finset.sum_image hi.injOn,
    Finset.sum_image hi.injOn,mul_sub,Finset.mul_sum,Finset.mul_sum]; rfl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
