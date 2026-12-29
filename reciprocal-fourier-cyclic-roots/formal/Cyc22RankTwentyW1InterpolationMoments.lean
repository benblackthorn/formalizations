module

public import Cyc22PrimeInterpolation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.ZMod.Basic

public section

/-! Two tests give the normalized w=1 sign moments. A degree-at-most-six polynomial agrees with
the sign word, and a second agrees with its product by X, on the nine sites outside 0 and 1.
Their degree-at-most- seven difference has nine roots, so the first actually has degree at most
five. The weighted moments then follow from full-field power sums directly. No Lagrange division
or finite sign-mask scan is used. -/

noncomputable section
open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem c22_f11_sum_eval_zero_of_natDegree_le_nine (p : (ZMod 11)[X])
    (hp : p.natDegree ≤ 9) : (∑ r : ZMod 11, p.eval r) = 0 := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro n hn
  have hn' : n ≤ p.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hn)
  have hLt : n < Fintype.card (ZMod 11) - 1 := by
    rw [ZMod.card]
    omega
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod 11) n hLt, mul_zero]

/-- The actual two test polynomials need not be interpolated by a chosen
formula. Their difference is already too small to have nine roots. -/
theorem c22RankTwentyW1_sign_degree_five_of_two_tests (ε : ZMod 11 → ZMod 11)
    (p₀ p₁ : (ZMod 11)[X]) (hp₀ : p₀.natDegree ≤ 6) (hp₁ : p₁.natDegree ≤ 6)
    (he₀ : ∀ r : ZMod 11, r ≠ 0 → r ≠ 1 → p₀.eval r = ε r)
    (he₁ : ∀ r : ZMod 11, r ≠ 0 → r ≠ 1 → p₁.eval r = r * ε r) :
    p₀.natDegree ≤ 5 := by
  classical
  let R : Finset (ZMod 11) := ((Finset.univ : Finset (ZMod 11)).erase 0).erase 1
  have hOne : (1 : ZMod 11) ∈ (Finset.univ : Finset (ZMod 11)).erase 0 :=
    Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_univ _⟩
  have hR : R.card = 9 := by
    simp only [R, Finset.card_erase_of_mem hOne,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod 11)),
      Finset.card_univ, ZMod.card]
  have hMul : ((X : (ZMod 11)[X]) * p₀).natDegree ≤ 7 := calc
    _ ≤ (X : (ZMod 11)[X]).natDegree + p₀.natDegree := Polynomial.natDegree_mul_le
    _ ≤ 7 := by rw [Polynomial.natDegree_X]; omega
  let H := (X : (ZMod 11)[X]) * p₀ - p₁
  have hH : H.natDegree ≤ 7 :=
    (Polynomial.natDegree_sub_le_iff_left (p := X * p₀) (q := p₁)
      (hp₁.trans (by decide : 6 ≤ 7))).2 hMul
  have hZero : H = 0 := by
    by_contra hNZ
    have hRoots : R.val ⊆ H.roots := by
      intro r hr
      have hx : r ∈ R := hr
      have h₁ := (Finset.mem_erase.mp hx).1
      have h₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      apply (Polynomial.mem_roots hNZ).2
      change (((X : (ZMod 11)[X]) * p₀) - p₁).eval r = 0
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, he₀ r h₀ h₁,
        he₁ r h₀ h₁, sub_self]
    have hBound : R.card ≤ H.natDegree := Polynomial.card_le_degree_of_subset_roots hRoots
    omega
  by_cases h : p₀ = 0
  · simp [h]
  · have hEqP : (X : (ZMod 11)[X]) * p₀ = p₁ := sub_eq_zero.mp hZero
    have hEq := congrArg Polynomial.natDegree hEqP
    rw [Polynomial.natDegree_X_mul h] at hEq
    omega

/-- L40's three weighted moments, on the full field. The two omitted
keys contribute zero because the weight includes X(X−1). -/
theorem c22RankTwentyW1_weighted_sign_moments_of_two_tests (ε : ZMod 11 → ZMod 11)
    (p₀ p₁ : (ZMod 11)[X]) (hp₀ : p₀.natDegree ≤ 6) (hp₁ : p₁.natDegree ≤ 6)
    (he₀ : ∀ r : ZMod 11, r ≠ 0 → r ≠ 1 → p₀.eval r = ε r)
    (he₁ : ∀ r : ZMod 11, r ≠ 0 → r ≠ 1 → p₁.eval r = r * ε r) (k : Fin 3) :
    (∑ r : ZMod 11, ε r * r^(k.val+1) * (r-1)) = 0 := by
  have hSmall := c22RankTwentyW1_sign_degree_five_of_two_tests ε p₀ p₁ hp₀ hp₁ he₀ he₁
  let Q := p₀ * X^(k.val+1) * (X-1)
  have hPow : ((X : (ZMod 11)[X])^(k.val+1)).natDegree ≤ k.val+1 :=
    Polynomial.natDegree_X_pow_le (k.val+1)
  have hLin : ((X : (ZMod 11)[X])-1).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le_iff_left (p := X) (q := (1 : (ZMod 11)[X])) (by simp)).2 (by simp)
  have hMid : (p₀ * X^(k.val+1)).natDegree ≤ 8 := calc
    _ ≤ p₀.natDegree + ((X : (ZMod 11)[X])^(k.val+1)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 8 := by have hk := k.isLt; omega
  have hQ : Q.natDegree ≤ 9 := calc
    _ ≤ (p₀ * X^(k.val+1)).natDegree + ((X : (ZMod 11)[X])-1).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 9 := by omega
  have hEval (r : ZMod 11) : Q.eval r = ε r * r^(k.val+1) * (r-1) := by
    by_cases h₀ : r = 0
    · subst r
      have hN : k.val+1 ≠ 0 := by omega
      simp [Q,zero_pow hN]
    · by_cases h₁ : r = 1
      · subst r
        simp [Q]
      · simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_sub, Polynomial.eval_one, he₀ r h₀ h₁]
  calc
    _ = ∑ r : ZMod 11, Q.eval r := Finset.sum_congr rfl (fun r _ => (hEval r).symm)
    _ = 0 := c22_f11_sum_eval_zero_of_natDegree_le_nine Q hQ

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
