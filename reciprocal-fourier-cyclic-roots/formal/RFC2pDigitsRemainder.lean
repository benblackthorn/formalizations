module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton.Digits

open scoped BigOperators

noncomputable section

open Polynomial (X C)

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- Roots are translated before taking a monic remainder, over the
integral coefficient ring. Empty lists give the constant one. -/
@[expose] def nodes (x : Fin n → R) : Polynomial R :=
  ∏ i : Fin n, (X - C (x i - 1))

theorem monic_nodes (x : Fin n → R) : (nodes x).Monic :=
  Polynomial.monic_prod_X_sub_C (fun i => x i - 1) Finset.univ

/-- Coefficient of the shifted power reduced modulo the node polynomial. -/
@[expose] def word (x : Fin n → R) (v : ℕ) (i : Fin n) : R :=
  (((X+1)^v : Polynomial R) %ₘ nodes x).coeff i.val

theorem node_zero (x : Fin n → R) (i : Fin n) :
    (nodes x).eval (x i - 1) = 0 := by
  rw [nodes,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

theorem word_eval [IsDomain R] (x : Fin n → R) (v : ℕ) (i : Fin n) :
    (∑ k : Fin n, (x i - 1)^k.val * word x v k) = x i ^ v := by
  let f : Polynomial R := (X+1)^v
  have hd : (nodes x).degree ≤ (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (monic_nodes x).ne_zero]
    simp only [nodes,Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ,Fintype.card_fin,le_refl]
  have h := Polynomial.sum_modByMonic_coeff (p := f) (monic_nodes x) hd
  have hg := congrArg (Polynomial.eval (x i-1)) h
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_monomial] at hg
  have hr := congrArg (Polynomial.eval (x i-1))
    (Polynomial.modByMonic_add_div f (nodes x))
  rw [Polynomial.eval_add,Polynomial.eval_mul,node_zero,zero_mul,add_zero] at hr
  calc
    _ = ∑ k : Fin n, word x v k * (x i - 1)^k.val :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = (f %ₘ nodes x).eval (x i - 1) := hg
    _ = x i ^ v := by rw [hr]; simp [f]

theorem map_nodes (φ : R →+* S) (x : Fin n → R) :
    (nodes x).map φ = nodes (φ ∘ x) := by
  simp [nodes,Polynomial.map_prod]

/-- In particular one may compute the coefficients already in a
quotient ring. This step uses only monicity, not field division. -/
theorem map_word (φ : R →+* S) (x : Fin n → R) (v : ℕ) (i : Fin n) :
    φ (word x v i) = word (φ ∘ x) v i := by
  rw [word,← Polynomial.coeff_map,Polynomial.map_modByMonic φ (monic_nodes x),
    map_nodes]
  simp only [word,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,Polynomial.map_one]

end

end Legendre.Kary.Signed.C2pNewton.Digits
