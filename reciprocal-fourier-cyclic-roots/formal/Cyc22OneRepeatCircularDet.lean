module

public import Cyc22Phi11Support
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin

public section

namespace RF.CyclicRootRoles.At22.OneRepeatCircular

open Polynomial
open scoped BigOperators
open RF.CyclicRootRoles.At22.Phi11Support (Reduced toPoly vector_zero degree_bound)

/-- Sparse signed monomials; exponents are read modulo eleven only at evaluation. -/
abbrev Terms := List (ℕ × ℤ)

variable {R : Type*} [CommRing R]

/-- Weighted sum of powers with exponents reduced modulo eleven. -/
@[expose] def evalTerms (w : R) (t : Terms) : R :=
  (t.map fun p => (p.2 : R) * w ^ (p.1 % 11)).sum

/-- Product expansion adding exponents and multiplying coefficients. -/
@[expose] def times (a b : Terms) : Terms :=
  a.flatMap fun p => b.map fun q => (p.1 + q.1, p.2 * q.2)

/-- Coefficient total for terms in one exponent class modulo eleven. -/
@[expose] def bucket (a : Terms) (i : Fin 11) : ℤ :=
  (a.map fun p => if p.1 % 11 = i.val then p.2 else 0).sum

/-- Laplace expansion with its actual alternating column signs. No untrusted
hash or determinant value enters the checker. -/
@[expose] def detTerms : (n : ℕ) → Matrix (Fin n) (Fin n) Terms → Terms
  | 0, _ => [(0, 1)]
  | n+1, M =>
    (List.ofFn fun j : Fin (n+1) =>
      times [(0, (-1 : ℤ)^j.val)] (times (M 0 j)
        (detTerms n (M.submatrix Fin.succ j.succAbove)))).flatten

/-- Equality of all eleven coefficient totals with the last one. -/
@[expose] def constantBuckets (a : Terms) : Prop :=
  ∀ i : Fin 11, bucket a i = bucket a 10

instance (a : Terms) : Decidable (constantBuckets a) :=
  inferInstanceAs (Decidable (∀ i : Fin 11, bucket a i = bucket a 10))

theorem pow_reduce (w : R) (hw : w ^ (11 : ℕ) = 1) (n : ℕ) :
    w ^ (n % 11) = w ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 11, pow_add, pow_mul, hw, one_pow, mul_one]

theorem eval_append (w : R) (a b : Terms) :
    evalTerms w (a ++ b) = evalTerms w a + evalTerms w b := by
  simp [evalTerms]

private theorem eval_row (w : R) (hw : w ^ (11 : ℕ) = 1) (p : ℕ × ℤ) (b : Terms) :
    evalTerms w (b.map fun q => (p.1 + q.1, p.2 * q.2)) =
      ((p.2 : R) * w ^ (p.1 % 11)) * evalTerms w b := by
  induction b with
  | nil => simp [evalTerms]
  | cons x xs ih =>
    change ((p.2 * x.2 : ℤ) : R) * w ^ ((p.1+x.1) % 11) +
      evalTerms w (xs.map fun q => (p.1 + q.1, p.2 * q.2)) =
        ((p.2 : R) * w ^ (p.1 % 11)) *
          ((x.2 : R) * w ^ (x.1 % 11) + evalTerms w xs)
    rw [ih, Int.cast_mul, pow_reduce w hw (p.1+x.1), pow_add,
      pow_reduce w hw p.1, pow_reduce w hw x.1]
    ring

theorem eval_times (w : R) (hw : w ^ (11 : ℕ) = 1) (a b : Terms) :
    evalTerms w (times a b) = evalTerms w a * evalTerms w b := by
  induction a with
  | nil => simp [times, evalTerms]
  | cons p a ih =>
    change evalTerms w ((b.map fun q => (p.1+q.1,p.2*q.2)) ++ times a b) =
      ((p.2 : R)*w^(p.1%11)+evalTerms w a)*evalTerms w b
    rw [eval_append, eval_row w hw, ih, add_mul]

private theorem eval_fin_concat (w : R) (n : ℕ) (f : Fin n → Terms) :
    evalTerms w (List.ofFn f).flatten = ∑ i, evalTerms w (f i) := by
  induction n with
  | zero => simp [evalTerms]
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, eval_append, Fin.sum_univ_succ, ih]

theorem eval_detTerms (w : R) (hw : w ^ (11 : ℕ) = 1)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) Terms) :
    evalTerms w (detTerms n A) = (A.map (evalTerms w)).det := by
  induction n with
  | zero => simp [detTerms, evalTerms, Matrix.det_fin_zero]
  | succ n ih =>
    rw [detTerms, eval_fin_concat, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_times w hw, eval_times w hw, ih]
    change evalTerms w [(0, (-1 : ℤ)^j.val)] *
      (evalTerms w (A 0 j) * ((A.submatrix Fin.succ j.succAbove).map (evalTerms w)).det) =
      (-1 : R)^j.val * evalTerms w (A 0 j) *
        ((A.submatrix Fin.succ j.succAbove).map (evalTerms w)).det
    simp [evalTerms, Int.cast_pow, mul_assoc]

private theorem eval_buckets (w : R) (a : Terms) :
    evalTerms w a = ∑ i : Fin 11, (bucket a i : R) * w ^ i.val := by
  induction a with
  | nil => simp [evalTerms, bucket]
  | cons p a ih =>
    let k : Fin 11 := ⟨p.1 % 11, Nat.mod_lt _ (by decide)⟩
    have split (i : Fin 11) :
        (bucket (p :: a) i : R) * w ^ i.val =
        (if i = k then (p.2 : R) * w ^ k.val else 0) + (bucket a i : R) * w ^ i.val := by
      by_cases h : i=k
      · subst i
        simp [bucket, k, Int.cast_add, add_mul]
      · have ne : p.1 % 11 ≠ i.val := fun e => h (Fin.ext e.symm)
        simp [bucket, ne, h]
    change (p.2 : R) * w ^ k.val + evalTerms w a = _
    simp_rw [split]
    rw [Finset.sum_add_distrib, ← ih]
    congr 1
    symm
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ h
      simp [h]
    · simp

private theorem reduced_at {w : ℂ} (hw : IsPrimitiveRoot w 11) (c : Reduced) :
    aeval w (toPoly c) = 0 ↔ c = 0 := by
  have deg : (minpoly ℤ w).natDegree = 10 := by
    rw [← cyclotomic_eq_minpoly hw (by decide), natDegree_cyclotomic]
    decide
  constructor
  · intro hz
    apply (vector_zero c).mp
    by_contra hn
    have dvd := minpoly.isIntegrallyClosed_dvd (hw.isIntegral (by decide)) hz
    have lower := natDegree_le_of_dvd dvd hn
    rw [deg] at lower
    exact (by decide : ¬ (10 : ℕ) ≤ 9) (lower.trans (degree_bound c))
  · intro hc
    rw [(vector_zero c).mpr hc, map_zero]

theorem evalTerms_eq_zero_iff {w : ℂ} (hw : IsPrimitiveRoot w 11) (a : Terms) :
    evalTerms w a = 0 ↔ constantBuckets a := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let c : Reduced := fun i => bucket a i.castSucc - bucket a 10
  have root : aeval w (cyclotomic 11 ℤ) = 0 := by
    rw [cyclotomic_eq_minpoly hw (by decide), minpoly.aeval]
  have sumzero : (∑ i : Fin 11, w ^ i.val) = 0 := by
    rw [cyclotomic_prime ℤ 11, map_sum] at root
    simpa [Fin.sum_univ_eq_sum_range, map_pow, aeval_X] using root
  have reduce : evalTerms w a = aeval w (toPoly c) := by
    rw [eval_buckets, toPoly, map_sum]
    simp only [aeval_def, eval₂_monomial, c]
    have sumsplit : (∑ i : Fin 11, (bucket a i : ℂ) * w ^ i.val) =
        (∑ i : Fin 11, ((bucket a i : ℂ) - bucket a 10) * w ^ i.val) := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sumzero, mul_zero, sub_zero]
    rw [sumsplit, Fin.sum_univ_castSucc]
    norm_num
  rw [reduce, reduced_at hw]
  constructor
  · intro e i
    refine Fin.lastCases rfl (fun j => ?_) i
    exact sub_eq_zero.mp (congrFun e j)
  · intro h
    funext i
    exact sub_eq_zero.mpr (h i.castSucc)

theorem det_zero_iff {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) Terms) :
    (A.map (evalTerms w)).det = 0 ↔ constantBuckets (detTerms n A) := by
  rw [← eval_detTerms w hw.pow_eq_one n A, evalTerms_eq_zero_iff hw]

end RF.CyclicRootRoles.At22.OneRepeatCircular
