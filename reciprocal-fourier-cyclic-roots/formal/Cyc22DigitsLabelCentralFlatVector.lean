module

public import Cyc22CapWave
public import Cyc22PrimeSignPolynomial
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.C22PrimeNewton (atValue zero_of_two_values)
attribute [local instance] primeFact

/-- Integer coefficients indexed by field residues. -/
abbrev CoeffRow := F → ℤ

/-- Integral digit vectors can be read over the complex numbers
and also over the residue field. Keep the result additive. -/
@[expose] def pairWith {R : Type*} [CommRing R] (g : F → R) : CoeffRow →+ R where
  toFun a := ∑ i : F, (a i : R) * g i
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem pair_eval {R : Type*} [CommRing R] (g : F → R) (a : CoeffRow) :
    pairWith g a = ∑ i : F, (a i : R) * g i := rfl

/-- Pairing of the coefficient row with a specified Fourier wave. -/
abbrev priceAt (q : C22ProjectiveRoot) (k : F) :=
  pairWith (fun i : F => capWave q (k*i))

/-- Sum of an integer coefficient row by pairing with the constant one. -/
abbrev massAt := pairWith (fun _ : F => (1 : ℤ))

/-- Integer polynomial with exponents given by scaled field residues. -/
@[expose] def sheetPoly (k : F) (a : CoeffRow) : Polynomial ℤ :=
  ∑ i : F, Polynomial.monomial (k*i).val (a i)

theorem sheet_degree (k : F) (a : CoeffRow) : (sheetPoly k a).natDegree ≤ 10 := by
  unfold sheetPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro i _
  apply (Polynomial.natDegree_monomial_le _).trans
  have h : (k*i).val < 11 := ZMod.val_lt _
  omega

theorem sheet_coeff {k : F} (hk : k ≠ 0) (a : CoeffRow) (j : F) :
    (sheetPoly k a).coeff (k*j).val = a j := by
  rw [sheetPoly,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Polynomial.coeff_monomial_same]
  · intro i _ hi
    apply Polynomial.coeff_monomial_of_ne
    intro h
    exact hi (mul_left_cancel₀ hk (ZMod.val_injective 11 h.symm))

theorem sheet_eval {R : Type*} [CommRing R] (x : R) (k : F) (a : CoeffRow) :
    atValue x (sheetPoly k a) = pairWith (fun i => x ^ (k*i).val) a := by
  rw [sheetPoly,map_sum,pair_eval]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Polynomial.aeval x (Polynomial.monomial (k*i).val (a i)) = _
  rw [Polynomial.aeval_monomial]
  simp

theorem price_exact (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0) {a b : CoeffRow}
    (he : massAt a = massAt b) : priceAt q k a = priceAt q k b ↔ a = b := by
  refine ⟨fun h => ?_,fun h => congrArg _ h⟩
  have hs : sheetPoly k (a-b) = 0 := by
    apply zero_of_two_values (c22ActualCRTPrimeRoot_isPrimitiveRoot q) (sheet_degree k _)
    · rw [sheet_eval,map_sub]
      exact sub_eq_zero.mpr h
    · rw [sheet_eval,map_sub]
      simp only [one_pow]
      exact sub_eq_zero.mpr he
  funext j
  have hz := sheet_coeff hk (a-b) j
  rw [hs,Polynomial.coeff_zero,Pi.sub_apply] at hz
  exact sub_eq_zero.mp hz.symm

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
