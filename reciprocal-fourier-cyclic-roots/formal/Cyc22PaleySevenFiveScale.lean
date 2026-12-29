module

public import Cyc22PaleySevenFiveOverlap

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- The frequency variable of the normalized problem is one unit
times the original character, not a separately chosen root. -/
abbrev chi (q : C22ProjectiveRoot) (g t : F) := capWave q (g*t)

theorem chi_add (q : C22ProjectiveRoot) (g s t : F) :
    chi q g (s+t) = chi q g s * chi q g t := by
  rw [chi,mul_add,capWave_add]

theorem chi_zero (q : C22ProjectiveRoot) (g : F) : chi q g 0 = 1 := by
  rw [chi,mul_zero,capWave_zero]

theorem chi_unit (q : C22ProjectiveRoot) (g t : F) : chi q g t ≠ 0 :=
  capWave_ne _ _

theorem chi_neg (q : C22ProjectiveRoot) (g t : F) :
    chi q g (-t) = (chi q g t)⁻¹ := by
  apply mul_left_cancel₀ (chi_unit q g t)
  rw [← chi_add,add_neg_cancel,chi_zero,mul_inv_cancel₀ (chi_unit _ _ _)]

theorem chi_pow (q : C22ProjectiveRoot) (g x : F) (i : ℕ) :
    chi q g ((i:F)*x) = chi q g x^i := by
  induction i with
  | zero => rw [Nat.cast_zero,zero_mul,chi_zero,pow_zero]
  | succ i ih => rw [Nat.cast_succ,add_mul,one_mul,chi_add,ih,pow_succ]

/-- Affine image of the selected row pattern. -/
abbrev liftRows (y d : F) (R : Keys) := R.image (fun t => y+t*d)
/-- Signal evaluated at translated and scaled rows with the frequency phase restored. -/
abbrev pull (q : C22ProjectiveRoot) (y d z : F) (A : Signal) : Signal :=
  fun u => A (y+u*d) * capWave q (z*(y+u*d))
/-- Weighted character sum over the chosen row set. -/
abbrev spread (q : C22ProjectiveRoot) (g : F) (R : Keys) (a : Signal) (t : F) :=
  ∑ u ∈ R, a u * chi q g (t*u)
/-- Two oppositely directed waves with independent coefficients. -/
abbrev pair (q : C22ProjectiveRoot) (g : F) (b c : ℂ) (t : F) :=
  b*chi q g t + c*chi q g (-t)

variable {q : C22ProjectiveRoot} {R : Keys} {A : Signal} {y d : F}

theorem expand_ft (z l t : F) (hd : d ≠ 0) (ha : Within (liftRows y d R) A) :
    ft q A (z+t*l) = capWave q (t*l*y) * spread q (d*l) R (pull q y d z A) t := by
  rw [ft_wave]
  have cut : (∑ x, A x * capWave q ((z+t*l)*x)) =
      ∑ x ∈ liftRows y d R, A x * capWave q ((z+t*l)*x) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    rw [show A x = 0 from Classical.byContradiction (fun he => hx (ha x he)),zero_mul]
  rw [cut,liftRows,Finset.sum_image (SixField.affine_inj y hd).injOn,spread,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pull,chi,show (z+t*l)*(y+x*d) = t*l*y + (z*(y+x*d)+d*l*(t*x)) by ring,
    capWave_add,capWave_add]
  ring

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → ends

theorem ends_read (y d : F) : liftRows y d ends = SixField.shorter y d := by
  simp [liftRows,ends,SixField.shorter,sub_eq_add_neg]

theorem spread_ends (q : C22ProjectiveRoot) (g : F) (a : Signal) (t : F) :
    spread q g ends a t = pair q g (a 1) (a (-1)) t := by
  have h : (1:F) ∉ ({-1} : Keys) := by decide
  rw [spread,ends,Finset.sum_insert h,Finset.sum_singleton,mul_one,mul_neg_one,pair]

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
