module

public import Cyc22BandEight64NoHoleMonicBlocks
public import Cyc22BandEight64NoHoleEqualMeanField
public import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open Polynomial
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (nodes nodes_monic nodes_degree nodes_root)

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A shared key has two different column slots. -/
@[expose] def bank (t : R) (a b : Fin 7 → ℕ) : Matrix (Fin 7) (Fin 7) R :=
  fun i j => if i.val < 5 ∨ j.val < 4 then t^(a i*b j) else -(t^(a i*b j))

theorem bank_map {S : Type*} [CommRing S] (f : R →+* S) (t : R) (a b : Fin 7 → ℕ) :
    f.mapMatrix (bank t a b) = bank (f t) a b := by
  apply Matrix.ext
  intro i j
  change f (bank t a b i j) = _
  by_cases h : i.val < 5 ∨ j.val < 4 <;> simp [bank,h]

/-- Both index sets are reindexed by the very same sum equivalence;
the final determinant has no permutation sign. Neither cross block
is a restriction on the source matrix. -/
theorem five_two_det (A M : Matrix (Fin 7) (Fin 7) R)
    (P : Matrix (Fin 5) (Fin 5) R) (Q : Matrix (Fin 2) (Fin 2) R)
    (first : ∀ i : Fin 5, ∀ j : Fin 7,
      A (i.castAdd 2) j = ∑ r : Fin 5, P i r * M (r.castAdd 2) j)
    (last : ∀ i : Fin 2, ∀ j : Fin 7,
      A (Fin.natAdd 5 i) j = ∑ r : Fin 2, Q i r * M (Fin.natAdd 5 r) j) :
    A.det = P.det * Q.det * M.det := by
  let e : Fin 5 ⊕ Fin 2 ≃ Fin 7 := finSumFinEquiv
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

/-- Monic division works over the integral polynomial ring before
specialization, including when the nodes later coalesce. -/
@[expose] def reduced (w : Fin n → R) (b : ℕ) (r : Fin n) : R :=
  (((X+1)^b : R[X]) %ₘ nodes w).coeff r.val

theorem reduced_eval [Nontrivial R] (w : Fin n → R) (b : ℕ) (i : Fin n) :
    ∑ r : Fin n, w i ^ r.val * reduced w b r = (w i + 1)^b := by
  have hs := sum_modByMonic_coeff (p := (X+1)^b) (nodes_monic w) (nodes_degree w).le
  have he := congrArg (evalRingHom (w i)) hs
  have value : (((X+1)^b : R[X]) %ₘ nodes w).eval (w i) = (w i+1)^b := by
    rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,nodes_root,zero_mul,sub_zero,
      eval_pow,eval_add,eval_X,eval_one]
  rw [map_sum,coe_evalRingHom,value] at he
  simpa only [reduced,coe_evalRingHom,eval_monomial,mul_comm] using he

theorem reduced_map {S : Type*} [CommRing S] (f : R →+* S)
    (w : Fin n → R) (b : ℕ) (r : Fin n) :
    f (reduced w b r) = reduced (fun i => f (w i)) b r := by
  have hn : (nodes w).map f = nodes (fun i => f (w i)) := by
    simp only [nodes,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]
  rw [reduced,← coeff_map,map_modByMonic f (nodes_monic w),hn,reduced]
  simp only [Polynomial.map_pow,Polynomial.map_add,map_X,Polynomial.map_one]

theorem reduced_zero (b : ℕ) (r : Fin n) :
    reduced (fun _ : Fin n => (0 : F₁₁)) b r = (b.choose r.val : F₁₁) := by
  have hn : nodes (fun _ : Fin n => (0 : F₁₁)) = X^n := by simp [nodes]
  rw [reduced,hn,modByMonic_eq_sub_mul_div,coeff_sub,coeff_X_pow_mul',
    ite_eq_right (Nat.not_le_of_lt r.isLt),sub_zero,coeff_X_add_one_pow]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
