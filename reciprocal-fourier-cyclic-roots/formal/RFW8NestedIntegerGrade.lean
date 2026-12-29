module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin

public section

noncomputable section

namespace RF.Central11.W8Nested

open Polynomial
open scoped BigOperators

/-- A general monic root polynomial of five actual elements of a
coefficient ring. We use this over the ordinary integer polynomial ring,
so no formal logarithm, valuation, or rational field is needed here. -/
private def fiveRootPoly {R : Type*} [CommRing R] (a : Fin 5 → R) : R[X] :=
  ∏ i : Fin 5, (X-C (a i))

private theorem five_root_monic {R : Type*} [CommRing R]
    (a : Fin 5 → R) : (fiveRootPoly a).Monic := by
  unfold fiveRootPoly
  exact monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)

private theorem root_prod_degree_le {R α : Type*} [CommRing R] [Nontrivial R]
    (a : α → R) (s : Finset α) :
    (∏ i ∈ s, (X-C (a i))).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    omega

private theorem five_root_degree {R : Type*} [CommRing R] [Nontrivial R]
    (a : Fin 5 → R) : (fiveRootPoly a).degree ≤ 5 := by
  have hd := root_prod_degree_le a (Finset.univ : Finset (Fin 5))
  rw [degree_eq_natDegree (five_root_monic a).ne_zero]
  exact_mod_cast (show (fiveRootPoly a).natDegree≤5 by
    simp [fiveRootPoly])

private theorem five_root_eval {R : Type*} [CommRing R]
    (a : Fin 5 → R) (i : Fin 5) : (fiveRootPoly a).eval (a i) = 0 := by
  unfold fiveRootPoly
  rw [← coe_evalRingHom, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private def remPower {R : Type*} [CommRing R]
    (a : Fin 5 → R) (c : ℕ) : R[X] :=
  (X^c) %ₘ fiveRootPoly a

private theorem rem_power_eval {R : Type*} [CommRing R]
    (a : Fin 5 → R) (i : Fin 5) (c : ℕ) :
    (remPower a c).eval (a i) = (a i)^c := by
  have e := congrArg (fun f : R[X] => f.eval (a i))
    (modByMonic_add_div (X^c : R[X]) (fiveRootPoly a))
  simpa [remPower,eval_add,eval_mul,five_root_eval] using e

private theorem rem_power_sum {R : Type*} [CommRing R] [Nontrivial R]
    (a : Fin 5 → R) (i : Fin 5) (c : ℕ) :
    (∑ k : Fin 5, (a i)^k.val*(remPower a c).coeff k.val) = (a i)^c := by
  have e := congrArg (fun f : R[X] => f.eval (a i))
    (sum_modByMonic_coeff (p := (X^c : R[X])) (five_root_monic a)
      (n := 5) (five_root_degree a))
  change evalRingHom (a i) _ = _ at e
  rw [map_sum] at e
  simp only [coe_evalRingHom,eval_monomial] at e
  calc
    _ = (remPower a c).eval (a i) := by
      simpa only [remPower,mul_comm] using e
    _ = _ := rem_power_eval a i c

/-- Every actual five-column power matrix factors through its
Vandermonde, by reducing each column's monomial modulo the monic
root polynomial. The column exponents need not be consecutive. -/
theorem power_matrix_det_factor {R : Type*} [CommRing R] [Nontrivial R]
    (a : Fin 5 → R) (c : Fin 5 → ℕ) :
    (Matrix.vandermonde a).det ∣ Matrix.det (fun i j : Fin 5 => a i^c j) := by
  let B : Matrix (Fin 5) (Fin 5) R :=
    fun i j => (remPower a (c j)).coeff i.val
  have e : (fun i j : Fin 5 => a i^c j) = Matrix.vandermonde a*B := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.vandermonde_apply,B]
    exact (rem_power_sum a i (c j)).symm
  rw [e,Matrix.det_mul]
  exact dvd_mul_right _ _

/-- The shifted raw integer Fourier power matrix, evaluated at T=1+X. -/
@[expose] def shiftedIntegerMinor (a c : Fin 5 → ℕ) : ℤ[X] :=
  Matrix.det (fun i j : Fin 5 => (1+X)^(a i*c j))

private theorem shifted_var_grade (a : Fin 5 → ℕ) (i j : Fin 5) :
    (X : ℤ[X]) ∣ (1+X)^(a j)-(1+X)^(a i) := by
  have hd : (X : ℤ[X])^1 ∣ (1+X)^(a j)-(1+X)^(a i) := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    have eq : k=0 := by omega
    rw [eq,coeff_sub,coeff_one_add_X_pow,coeff_one_add_X_pow]
    simp
  simpa only [pow_one] using hd

/-- Each of the ten actual row-pair differences contributes one factor X.
This is a universal integer divisibility proof, not an expansion of
the physical masks or a finite characteristic rank test. -/
theorem shifted_integer_minor_grade (a c : Fin 5 → ℕ) :
    (X : ℤ[X])^10 ∣ shiftedIntegerMinor a c := by
  classical
  let T : Fin 5 → ℤ[X] := fun i => (1+X)^(a i)
  have d := power_matrix_det_factor T c
  have e : shiftedIntegerMinor a c = Matrix.det (fun i j : Fin 5 => T i^c j) := by
    unfold shiftedIntegerMinor
    apply congrArg Matrix.det
    ext i j
    simp [T,pow_mul]
  rw [e]
  apply dvd_trans ?_ d
  rw [Matrix.det_vandermonde]
  have hd (i j : Fin 5) : (X : ℤ[X]) ∣ T j-T i := shifted_var_grade a i j
  choose f hf using hd
  simp_rw [hf,Finset.prod_mul_distrib]
  have hc : ∀ i : Fin 5, ((Finset.Ioi i : Finset (Fin 5))).card=4-i.val := by decide
  have grade : (∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (X : ℤ[X])) = X^10 := by
    simp [Finset.prod_const,hc,Fin.prod_univ_succ]; ring
  rw [grade]
  exact dvd_mul_right _ _

end RF.Central11.W8Nested
end
