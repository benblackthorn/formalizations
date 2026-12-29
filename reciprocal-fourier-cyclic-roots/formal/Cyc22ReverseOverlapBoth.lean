module

import Cyc22PaleySevenFiveScale
public import Cyc22ReverseOverlapResidue
import Cyc22TwelveCyclotomic
import Mathlib.Data.Int.Cast.Lemmas

/-! Complex vanishing makes the eleven integral coefficients equal; augmentation makes each zero. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits renaming root11 → primitive

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

theorem coin_equality (q : C22ProjectiveRoot) {P : ℤ[X]} (h : P.natDegree < 11)
    (z : atRoot (q.val ^ 12) P = 0) (i : F) : P.coeff i.val = P.coeff (10 : F).val := by
  let f := fun j : F => (P.coeff j.val : ℚ)
  have same : (∑ j : F, algebraMap ℚ ℂ (f j) * phase q j) = 0 := by
    rw [read_small _ h] at z
    simpa only [f, map_intCast, phase,SevenField.FiveSide.chi] using z
  have w := Twelve.Fold.constant q same i
  exact Int.cast_injective (show (P.coeff i.val : ℚ) = (P.coeff (10 : F).val : ℚ) from w)

theorem small_zero (q : C22ProjectiveRoot) {P : ℤ[X]} (h : P.natDegree < 11)
    (z : atRoot (q.val ^ 12) P = 0) (m : atRoot (1 : ℤ) P = 0) : P = 0 := by
  rw [read_small _ h] at m
  have sum : (∑ _ : F, P.coeff (10 : F).val) = 0 := by
    calc
      _ = ∑ i : F, P.coeff i.val := Finset.sum_congr rfl
        (fun i _ => (coin_equality q h z i).symm)
      _ = 0 := by simpa using m
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at sum
  have last : P.coeff (10 : F).val = 0 := (mul_eq_zero.mp sum).resolve_left (by decide)
  ext n
  rw [coeff_zero]
  by_cases hn : n < 11
  · have a := (coin_equality q h z (n : F)).trans last
    rwa [ZMod.val_natCast_of_lt hn] at a
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem cycle_dvd (q : C22ProjectiveRoot) {P : ℤ[X]}
    (z : atRoot (q.val ^ 12) P = 0) (m : atRoot (1 : ℤ) P = 0) : cycle11 ∣ P := by
  have rem := small_zero q (small_remainder P) (remainder_zero (primitive q).pow_eq_one z)
    (remainder_zero (one_pow 11) m)
  refine ⟨P /ₘ cycle11, ?_⟩
  have e := modByMonic_add_div P cycle11
  rw [rem, zero_add] at e
  exact e.symm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
