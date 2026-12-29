module

public import Cyc22PrimeSpecialize
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C22PrimeNewton

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton

noncomputable section

attribute [local instance] primeFact

/-- Vanishing at 1 is essential for degree ten; the cyclotomic
polynomial itself vanishes at w but not at 1. -/
theorem zero_of_two_values {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {f : Polynomial ℤ} (hd : f.natDegree ≤ 10) (h : atValue w f = 0)
    (ho : atValue (1 : ℤ) f = 0) : f = 0 := by
  have hdiv : Polynomial.cyclotomic 11 ℤ ∣ f := by
    rw [Polynomial.cyclotomic_eq_minpoly hw (by decide)]
    exact minpoly.isIntegrallyClosed_dvd (hw.isIntegral (by decide)) h
  obtain ⟨g,rfl⟩ := hdiv
  by_cases hg : g = 0
  · rw [hg,mul_zero]
  rw [Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero 11 ℤ) hg,
    Polynomial.natDegree_cyclotomic,Nat.totient_prime (by decide : Nat.Prime 11)] at hd
  have hc : g = Polynomial.C (g.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hv : atValue (1 : ℤ) (Polynomial.cyclotomic 11 ℤ) = 11 := by
    change Polynomial.aeval (1 : ℤ) (Polynomial.cyclotomic 11 ℤ) = 11
    rw [Polynomial.aeval_def,Polynomial.eval₂_one_cyclotomic_prime]; rfl
  have he : atValue (1 : ℤ) g = g.coeff 0 := by
    calc
      _ = atValue (1 : ℤ) (Polynomial.C (g.coeff 0)) := congrArg _ hc
      _ = g.coeff 0 := by
        change Polynomial.aeval (1 : ℤ) (Polynomial.C (g.coeff 0)) = _
        rw [Polynomial.aeval_C]; rfl
  rw [map_mul,hv,he] at ho
  have hz : g.coeff 0 = 0 := (mul_eq_zero.mp ho).resolve_left (by decide)
  rw [hz,map_zero] at hc
  exact (hg hc).elim

/-- Sum of monomials at the representatives of the scaled residues. -/
@[expose] def digitWord (P : Finset F) (t : F) : Polynomial ℤ :=
  ∑ u ∈ P, Polynomial.X ^ (u*t).val

theorem digit_degree (P : Finset F) (t : F) : (digitWord P t).natDegree ≤ 10 := by
  unfold digitWord
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro u _
  rw [Polynomial.natDegree_X_pow]
  have h : (u*t).val < 11 := ZMod.val_lt _
  omega

theorem digit_eval {R : Type*} [CommRing R] (w : R) (P : Finset F) (t : F) :
    atValue w (digitWord P t) = ∑ u ∈ P, w ^ (u*t).val := by
  simp only [digitWord,map_sum,map_pow,atValue_X]

end

end Legendre.Kary.Signed.C22PrimeNewton
