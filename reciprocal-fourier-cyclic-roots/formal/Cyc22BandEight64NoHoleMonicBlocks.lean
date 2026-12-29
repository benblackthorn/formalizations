module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Product of linear factors indexed by the interpolation nodes. -/
@[expose] def nodes (u : Fin n → R) : R[X] :=
  ∏ i : Fin n, (X - C (u i))

theorem nodes_monic (u : Fin n → R) : (nodes u).Monic :=
  monic_prod_X_sub_C u Finset.univ

theorem nodes_degree [Nontrivial R] (u : Fin n → R) : (nodes u).degree = n := by
  rw [degree_eq_natDegree (nodes_monic u).ne_zero]
  simp [nodes]

theorem nodes_root (u : Fin n → R) (i : Fin n) : (nodes u).eval (u i) = 0 := by
  rw [nodes,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Coefficients of the monic remainder; no inverse or division by a
difference. In the integral application the entries of u are polynomials. -/
@[expose] def remainder (u : Fin n → R) (k : ℕ) (r : Fin n) : R :=
  ((X ^ k : R[X]) %ₘ nodes u).coeff r.val

theorem interpolate [Nontrivial R] (u : Fin n → R) (k : ℕ) (i : Fin n) :
    ∑ r : Fin n, u i ^ r.val * remainder u k r = u i ^ k := by
  have hs := sum_modByMonic_coeff (p := X^k) (nodes_monic u) (nodes_degree u).le
  have he := congrArg (evalRingHom (u i)) hs
  have value : ((X^k : R[X]) %ₘ nodes u).eval (u i) = u i ^ k := by
    rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,nodes_root,zero_mul,sub_zero,
      eval_pow,eval_X]
  rw [map_sum,coe_evalRingHom,value] at he
  simpa only [remainder,coe_evalRingHom,eval_monomial,mul_comm] using he

/-- Both index sets are reindexed by the very same sum equivalence;
the final determinant has no permutation sign. Neither cross block
is a restriction on the source matrix. -/
theorem six_two_det (A M : Matrix (Fin 8) (Fin 8) R)
    (P : Matrix (Fin 6) (Fin 6) R) (Q : Matrix (Fin 2) (Fin 2) R)
    (first : ∀ i : Fin 6, ∀ j : Fin 8,
      A (i.castAdd 2) j = ∑ r : Fin 6, P i r * M (r.castAdd 2) j)
    (last : ∀ i : Fin 2, ∀ j : Fin 8,
      A (Fin.natAdd 6 i) j = ∑ r : Fin 2, Q i r * M (Fin.natAdd 6 r) j) :
    A.det = P.det * Q.det * M.det := by
  let e : Fin 6 ⊕ Fin 2 ≃ Fin 8 := finSumFinEquiv
  have fac : A.submatrix e e = Matrix.fromBlocks P 0 0 Q * M.submatrix e e := by
    apply Matrix.ext
    rintro (i | i) j
    · rw [Matrix.mul_apply,Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,
        Matrix.submatrix_apply]
      exact first i (e j)
    · rw [Matrix.mul_apply,Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,
        Matrix.submatrix_apply]
      exact last i (e j)
  have h := congrArg Matrix.det fac
  rwa [Matrix.det_submatrix_equiv_self,Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_submatrix_equiv_self] at h

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
