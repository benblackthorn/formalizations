module

import Cyc22EraseSplitPower
public import Cyc22PaleySevenFourNewton
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic (fermat)

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

private theorem six_coeff {S : Keys} (hc : S.card = 6) (c : ℕ → F)
    (he : ∀ x ∈ S, (∑ i ∈ Finset.range 6, c i * x^i) = 0) :
    ∀ j < 6, c j = 0 := by
  let f : Polynomial F := ∑ i ∈ Finset.range 6, Polynomial.C (c i) * Polynomial.X^i
  have hd : f.natDegree ≤ 5 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have h := Finset.mem_range.mp hi
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le i).trans (by omega))
  have hz : f = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f S ?_ (by omega)
    intro x hx
    simp only [f,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,he x hx]
  intro j hj
  have h := congrArg (fun p : Polynomial F => p.coeff j) hz
  simp only [f,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at h
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)] at h
  · simpa only [ite_true] using h
  · intro i _ hi
    exact ite_eq_right (Ne.symm hi)

/-- Coefficient list of the remainder in the two field parameters. -/
@[expose] def remCoeff (a b : F) : ℕ → F
  | 0 => -a*b
  | 1 => b+1-a^2
  | 2 => -3*a
  | 3 => 4*b+4
  | 4 => -3*a
  | 5 => b+1
  | _ => 0

/-- This is the product by X⁵+4X³+X−a minus X¹¹−X; in particular
the linear coefficient still contains the −a² term. -/
theorem rem_zero (a b x : F) (he : x^6+7*x^4+4*x^2+a*x+b = 0) :
    (∑ i ∈ Finset.range 6, remCoeff a b i * x^i) = 0 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,remCoeff]
  have char11 : (11 : F) = 0 := by decide
  linear_combination (x^5+4*x^3+x-a)*he - fermat x -
    (x^9+3*x^7+2*x^5)*char11

theorem last_two {S : Keys} (hc : S.card = 6) (a b : F)
    (he : ∀ x ∈ S, x^6+7*x^4+4*x^2+a*x+b = 0) : a = 0 ∧ b = 10 := by
  have h := six_coeff hc (remCoeff a b) (fun x hx => rem_zero a b x (he x hx))
  have h₄ : -3*a = 0 := h 4 (by decide)
  have h₅ : b+1 = 0 := h 5 (by decide)
  refine ⟨(mul_eq_zero.mp h₄).resolve_left (by decide),?_⟩
  exact (eq_neg_of_add_eq_zero_left h₅).trans (by decide)

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
