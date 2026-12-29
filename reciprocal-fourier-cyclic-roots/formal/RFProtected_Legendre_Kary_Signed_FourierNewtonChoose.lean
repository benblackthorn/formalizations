module

public import Mathlib.Algebra.Polynomial.Taylor
public import RFProtected_Legendre_Kary_Signed_FourierNewton
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Basic

public section

/-! At a repeated node 1, Newton coefficients are the binomial
coefficients. The resulting finite-field matrix is nonsingular by
ordinary Vandermonde evaluated on the monic falling powers. -/

namespace Legendre.Kary.Signed.Laurent.FourierNewton

open Polynomial

variable {R : Type*} [CommRing R]

theorem shifted_quot_coeff (P : R[X]) (x : R) (n k : ℕ) :
    (taylor x (quot P (fun _=>x) n)).coeff k=(taylor x P).coeff (n+k) := by
  induction n generalizing k with
  | zero => simp [quot]
  | succ n ih =>
    have E := congrArg (fun F : R[X] => (taylor x F).coeff (k+1))
      (quot_step P (fun _=>x) n)
    simp only [map_add,taylor_C,taylor_mul,map_sub,taylor_X,add_sub_cancel_right,
      coeff_add,coeff_C_succ,coeff_X_mul,zero_add] at E
    rw [E,ih]
    congr 1
    omega

theorem const_coeff (P : R[X]) (x : R) (k : ℕ) :
    coeff P (fun _=>x) k=(taylor x P).coeff k := by
  simpa only [taylor_coeff_zero,Nat.add_zero,coeff] using shifted_quot_coeff P x k 0

theorem choose_coeff (b k : ℕ) :
    coeff (X^b : R[X]) (fun _=>1) k=(b.choose k:R) := by
  rw [const_coeff,taylor_coeff,←monomial_one_right_eq_X_pow,hasseDeriv_monomial]
  simp

/-- Falling factorial polynomial of the specified degree. -/
noncomputable def fall {R : Type*} [CommRing R] (k : ℕ) : R[X] :=
  ∏ i∈Finset.range k,(X-C (i:R))

private theorem fall_monic (k : ℕ) : (fall (R:=R) k).Monic :=
  monic_prod_of_monic _ _ (fun _ _=>monic_X_sub_C _)

private theorem fall_natDegree [Nontrivial R] (k : ℕ) :
    (fall (R:=R) k).natDegree=k := by
  unfold fall
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem eval_fall (n k : ℕ) :
    (fall (R:=R) k).eval (n:R)=(n.descFactorial k:R) := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    have exp : fall (R:=R) (k+1)=fall k*(X-C (k:R)) := by
      simp only [fall,Finset.prod_range_succ]
    rw [exp,eval_mul,eval_sub,eval_X,eval_C,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases h : k≤n
    · rw [Nat.cast_sub h,mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,zero_mul,mul_zero]

theorem choose_matrix_det {p r : ℕ} [Fact p.Prime] (b : Fin r→ZMod p)
    (inj : Function.Injective b) :
    (Matrix.of (fun (i j : Fin r) => ((b j).val.choose i.val : ZMod p))).det≠0 := by
  classical
  let V := Matrix.of (fun (j i : Fin r) => ((b j).val.choose i.val : ZMod p))
  let F := Matrix.diagonal (fun i : Fin r => (i.val.factorial:ZMod p))
  have E : (Matrix.of (fun i j : Fin r => (fall (R:=ZMod p) ↑j).eval (b i)))=V*F := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (fall (R:=ZMod p) j.val).eval (b i)=
      ((b i).val.choose j.val:ZMod p)*(j.val.factorial:ZMod p)
    conv_lhs => rw [←ZMod.natCast_zmod_val (b i)]
    rw [eval_fall,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_comm]
  have T := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde b
    (fun i => fall (R:=ZMod p) i.val) (fun i => fall_natDegree i.val) (fun i => fall_monic i.val)
  rw [E,Matrix.det_mul] at T
  have VN : (Matrix.vandermonde b).det≠0 := Matrix.det_vandermonde_ne_zero_iff.mpr inj
  have W : V.det≠0 := (mul_ne_zero_iff.mp (fun h => VN (T ▸ h))).1
  change V.transpose.det≠0
  rwa [Matrix.det_transpose]

end Legendre.Kary.Signed.Laurent.FourierNewton
