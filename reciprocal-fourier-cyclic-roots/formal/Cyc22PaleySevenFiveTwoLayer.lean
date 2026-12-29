module

public import Cyc22PaleySevenFiveActualCoefficients

import Mathlib.Data.ZMod.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → ends

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

theorem duo_sum (q : C22ProjectiveRoot) (g r : F) :
    spread q g ends duo r = minorAt q g r := by
  have h : duo (-1) = -11 := by
    rw [duo,ite_eq_right (by decide : (-1:F) ≠ 1)]
  rw [spread_ends,pair,h,show duo 1 = 11 by simp [duo],minorAt,oddWave]
  ring

theorem mono_sum (q : C22ProjectiveRoot) (g : F) (b : Bool) (r : F) :
    spread q g cross (mono q g b) r = majorAt q g b r := by
  have h0 : (0:F) ∉ ({1,-1,2,-2} : Keys) := by decide
  have h1 : (1:F) ∉ ({-1,2,-2} : Keys) := by decide
  have h2 : (-1:F) ∉ ({2,-2} : Keys) := by decide
  have h3 : (2:F) ∉ ({-2} : Keys) := by decide
  rw [spread,cross,Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,
    Finset.sum_insert h3,Finset.sum_singleton]
  simp only [mul_zero,chi_zero,mul_one,mul_neg]
  have a : mono q g b 0 = oddWave q g 1 * coef0 b (evenWave q g 1) := by simp [mono]
  have u : mono q g b 1 = oddWave q g 1 * coef1 b (evenWave q g 1) := by simp [mono]
  have v : mono q g b (-1) = oddWave q g 1 * coef1 b (evenWave q g 1) := by simp [mono]
  have c : mono q g b 2 = oddWave q g 1 * coef2 b (evenWave q g 1) := rfl
  have d : mono q g b (-2) = oddWave q g 1 * coef2 b (evenWave q g 1) := rfl
  rw [a,u,v,c,d,majorAt,ansatz]
  unfold evenWave
  ring

theorem duo_live (q : C22ProjectiveRoot) (y z : F) {d : F} (hd : d ≠ 0) :
    install q y d z ends duo ≠ 0 := by
  intro h
  have e := pulled q y z hd ends duo (show (1:F) ∈ ends by decide)
  rw [h,pull,Pi.zero_apply,zero_mul,show duo 1 = 11 by simp [duo]] at e
  norm_num at e

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
