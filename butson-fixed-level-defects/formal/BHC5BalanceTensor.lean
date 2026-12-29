module

public import BHC5OrdinaryTrace
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

public section

/-! Both Gram identities survive the literal tensor, without
normalizing the Hadamard inputs as unitary matrices. -/

noncomputable section
open scoped ComplexConjugate
namespace Butson.SheetMeasure.Physical

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Row inner products equal the order on the diagonal and zero off it. -/
@[expose] def Gram (A : I → I → ℂ) : Prop := ∀ i k : I,
  (∑ j, A i j * conj (A k j)) = if i = k then (Fintype.card I : ℂ) else 0

/-- Entrywise unimodularity together with both scaled Gram identities. -/
structure Balanced (H : Matrix I I ℂ) : Prop where
  /-- Each entry has squared modulus one. -/
  flat : ∀ i j, H i j * conj (H i j) = 1
  /-- Distinct rows are orthogonal and every squared row norm equals the order. -/
  rows : Gram (fun i j => H i j)
  /-- Columns are pairwise orthogonal and each has squared norm equal to the matrix order. -/
  cols : Gram (fun i j => H j i)

theorem gram_pair {A : I → I → ℂ} {B : J → J → ℂ} (a : Gram A) (b : Gram B) :
    Gram (fun x y : I × J => A x.1 y.1 * B x.2 y.2) := by
  rintro ⟨i,k⟩ ⟨p,t⟩
  calc
    _ = (∑ j, A i j * conj (A p j)) * (∑ l, B k l * conj (B t l)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [map_mul]
      ring
    _ = _ := by
      rw [a i p, b k t, Fintype.card_prod, Nat.cast_mul]
      by_cases ei : i = p <;> by_cases ek : k = t <;> simp [ei, ek]

theorem balanced_pair {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (a : Balanced A) (b : Balanced B) :
    Balanced (Matrix.of (fun x y : I × J => A x.1 y.1 * B x.2 y.2)) := by
  refine ⟨?_, gram_pair a.rows b.rows, gram_pair a.cols b.cols⟩
  intro i j
  rw [Matrix.of_apply, map_mul, mul_mul_mul_comm, a.flat, b.flat, one_mul]

theorem gram_tensor {A : I → I → ℂ} (a : Gram A) (r : ℕ) :
    Gram (fun x y : Fin r → I => ∏ t, A (x t) (y t)) := by
  intro i k
  calc
    _ = ∏ t : Fin r, ∑ j : I, A (i t) j * conj (A (k t) j) := by
      rw [Fintype.prod_sum (κ := fun _ : Fin r => I)
        (fun t j => A (i t) j * conj (A (k t) j))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_prod, Finset.prod_mul_distrib]
    _ = _ := by
      unfold Gram at a
      simp only [a, Fintype.prod_ite_zero, Finset.prod_const, Fintype.card_fun,
        Finset.card_univ, Nat.cast_pow, funext_iff]
      split <;> simp_all

theorem balanced_tensor {H : Matrix I I ℂ} (h : Balanced H) (r : ℕ) :
    Balanced (Moments.tensor r H) := by
  refine ⟨?_, gram_tensor h.rows r, gram_tensor h.cols r⟩
  intro i j
  change (∏ t, H (i t) (j t)) * conj (∏ t, H (i t) (j t)) = 1
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun _ _ => h.flat _ _)

end Butson.SheetMeasure.Physical
end
