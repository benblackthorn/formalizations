module

import Cyc22DigitsLabel
public import Cyc22TwelveInversion
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Totient

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits renaming root11 → primitive
open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Fold
open Polynomial

/-- Generating polynomial of the indexed coefficients. -/
@[expose] def poly (r : K → ℚ) : ℚ[X] :=
  ∑ j, monomial j.val (r j)

theorem read_poly (r : K → ℚ) (i : K) : (poly r).coeff i.val = r i := by
  rw [← lcoeff_apply,poly,map_sum]
  simp only [lcoeff_apply,coeff_monomial_apply,(ZMod.val_injective 11).eq_iff]
  simp

theorem low {r : K → ℚ} (h : r 10 = 0) : (poly r).natDegree ≤ 9 := by
  unfold poly
  refine natDegree_sum_le_of_forall_le Finset.univ _ ?_
  intro j _
  by_cases hj : j = 10
  · simp [hj,h]
  refine (natDegree_monomial_le _).trans ?_
  have lt := j.val_lt
  have hn : j.val ≠ 10 := fun he => hj (ZMod.val_injective 11
    (he.trans (show 10 = (10 : K).val by decide)))
  omega

theorem constant (q : C22ProjectiveRoot) {r : K → ℚ}
    (h : (∑ j, algebraMap ℚ ℂ (r j) * phase q j) = 0) :
    ∀ j, r j = r 10 := by
  let s : K → ℚ := fun j => r j - r 10
  have hz : (∑ j, phase q j) = 0 := by
    simpa [show (1 : K) ≠ 0 by decide] using orthogonal q 1
  have hs : aeval (q.val^12) (poly s) = 0 := by
    rw [poly,map_sum]
    simp only [aeval_monomial,s,map_sub,Finset.sum_sub_distrib]
    change (∑ j, algebraMap ℚ ℂ (r j) * phase q j) -
      (∑ j, algebraMap ℚ ℂ (r 10) * phase q j) = 0
    rw [h, ← Finset.mul_sum,hz,mul_zero,sub_zero]
  have he : poly s = 0 := by
    by_contra hn
    have hd := natDegree_le_natDegree
      (minpoly.degree_le_of_ne_zero ℚ (q.val^12) hn hs)
    have hs' : s 10 = 0 := sub_self _
    have hi := hd.trans (low hs')
    rw [← cyclotomic_eq_minpoly_rat (primitive q) (by decide),
      natDegree_cyclotomic, Nat.totient_prime (by decide : Nat.Prime 11)] at hi
    omega
  intro j
  apply sub_eq_zero.mp
  change s j = 0
  rw [← read_poly s j,he,coeff_zero]

theorem zero_sum (q : C22ProjectiveRoot) {r : K → ℚ}
    (h : (∑ j, algebraMap ℚ ℂ (r j) * phase q j) = 0)
    (hs : (∑ j, r j) = 0) : ∀ j, r j = 0 := by
  have a := constant q h
  have hh : (∑ _j : K, r 10) = 0 :=
    (Finset.sum_congr rfl (fun j _ => (a j).symm)).trans hs
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card K = 11 by simp [K, ZMod.card]] at hh
  exact fun j => (a j).trans ((mul_eq_zero.mp hh).resolve_left (by norm_num))

end Fold

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
