module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.CoeffList
public import BHP6MarkedTraceInput
public import BHP6SignedBaseUnique
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm

public section

namespace BHP6.SignedBase

open Matrix Polynomial
open scoped BigOperators Polynomial
open BHP6.Dita.RawChart BHP6.MarkedTraceInput

/-- Sum of absolute coefficients, before any possible zero padding. -/
@[expose] def budget : List ℤ → ℤ
  | [] => 0
  | a :: xs => |a| + budget xs

private theorem budget_nonneg (l : List ℤ) : 0 ≤ budget l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact add_nonneg (abs_nonneg a) ih

/-- Constant, linear and quadratic coefficients after clearing the circle denominator. -/
private def digits (x : Triple) : List ℤ := [x.1+x.2.1, 2*x.2.2, x.1-x.2.1]

/-- Only 15 by 5 local tokens; no determinant or rank evaluation. Checking
both signs avoids assuming a gauge convention for the dephased columns. -/
private theorem weight_budget (p : Fin 15) (j : Fin 5) :
    (budget (digits (weight p j.succ).1) ≤ 2 ∧
      budget (digits (negTriple (weight p j.succ).1)) ≤ 2) ∧
    (budget (digits (weight p j.succ).2) ≤ 2 ∧
      budget (digits (negTriple (weight p j.succ).2)) ≤ 2) := by
  fin_cases p <;> fin_cases j <;> decide

/-- The bound is for the actual raw matrix at original labels. -/
theorem chart_budget (r : Fin 30) (c : Fin 25) :
    budget (chartCoefficients r c) ≤ 2 := by
  obtain ⟨⟨p, d⟩, rfl⟩ := (finProdFinEquiv : Fin 15 × Fin 2 ≃ Fin 30).surjective r
  obtain ⟨⟨h, j⟩, rfl⟩ := (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25).surjective c
  simp only [chartCoefficients, Equiv.symm_apply_apply]
  change budget (digits (rawTriple p d h j)) ≤ 2
  let w := if d = 0 then (weight p j.succ).1 else (weight p j.succ).2
  have both : budget (digits w) ≤ 2 ∧ budget (digits (negTriple w)) ≤ 2 := by
    dsimp only [w]
    split
    · exact (weight_budget p j).1
    · exact (weight_budget p j).2
  change budget (digits (if h.succ = (pair p).1 then w
    else if h.succ = (pair p).2 then negTriple w else (0,0,0))) ≤ 2
  split
  · exact both.1
  · split
    · exact both.2
    · decide

/-- Convolving a list of cost c with a coefficient-bounded polynomial
costs at most c times the original bound, independently of its degree. -/
theorem budget_mul (l : List ℤ) {q : ℤ[X]} {M : ℤ}
    (hq : ∀ n, |q.coeff n| ≤ M) (n : ℕ) :
    |(ofCoeffList l * q).coeff n| ≤ budget l * M := by
  have hM := (abs_nonneg _).trans (hq 0)
  induction l generalizing n with
  | nil => simp [budget]
  | cons a l ih =>
      have tail : |(X * (ofCoeffList l * q)).coeff n| ≤ budget l * M := by
        cases n with
        | zero =>
            rw [coeff_X_mul_zero, abs_zero]
            exact mul_nonneg (budget_nonneg _) hM
        | succ k =>
            rw [coeff_X_mul]
            exact ih k
      rw [ofCoeffList_cons, add_mul, mul_assoc, coeff_add, coeff_C_mul, budget, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ tail)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hq n) (abs_nonneg _)

/-- Selected order-21 submatrix with coefficients over the integers. -/
@[expose] noncomputable def integerMarked (m : Mark) : Matrix (Fin 21) (Fin 21) ℤ[X] :=
  Matrix.of fun i j => ofCoeffList (chartCoefficients (rmap m i) (cmap m j))

private theorem product_budget (m : Mark) (σ : Equiv.Perm (Fin 21))
    (S : Finset (Fin 21)) (n : ℕ) :
    |(∏ i ∈ S, integerMarked m (σ i) i).coeff n| ≤ (2 : ℤ)^S.card := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
      rw [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
      split <;> simp
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
      exact (budget_mul (chartCoefficients (rmap m (σ i)) (cmap m i)) ih n).trans
        (mul_le_mul_of_nonneg_right (chart_budget _ _) (pow_nonneg (by decide) _))

private theorem det_coeff_bound {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ[X]) (n : ℕ)
    (bound : ∀ σ : Equiv.Perm (Fin k), |(∏ i, A (σ i) i).coeff n| ≤ (2 : ℤ)^k) :
    |A.det.coeff n| ≤ (Nat.factorial k : ℤ) * 2^k := by
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), (2 : ℤ)^k := by
      apply Finset.sum_le_sum
      intro σ _
      have h := bound σ
      rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with hs | hs <;>
        simpa [hs] using h
    _ = _ := by simp [Fintype.card_perm]

/-- The unsigned coefficient envelope is 21! times 2^21, for either
printed mark. No size assumption on an evaluated inverse enters here. -/
theorem determinant_budget (m : Mark) (n : ℕ) :
    |(integerMarked m).det.coeff n| ≤ (Nat.factorial 21 : ℤ) * 2^21 := by
  apply det_coeff_bound
  intro σ
  simpa only [Finset.card_univ, Fintype.card_fin] using product_budget m σ Finset.univ n

end BHP6.SignedBase
