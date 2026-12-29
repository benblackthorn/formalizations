module

public import BHMainExceptionalSpaces

import Mathlib.Data.Fintype.BigOperators

public section

noncomputable section

namespace BHMain.Exceptional
open BHT11Amplify BHT11Prime.MarkCut
open scoped ComplexConjugate BigOperators

variable {I J K : Type} [Fintype I] [Fintype J] [Field K]

open BHT11Amplify renaming product → grid

theorem grid_gram (A : Matrix I I ℂ) (D : Matrix J J ℂ) (i t : I × J) :
    (∑ j, grid A D i j * conj (grid A D t j)) =
    (∑ j, A i.1 j * conj (A t.1 j)) * (∑ x, D i.2 x * conj (D t.2 x)) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [grid, Matrix.of_apply, map_mul]
  ring

theorem grid_hadamard {A : Matrix I I ℂ} {D : Matrix J J ℂ}
    (ha : hadamard A) (hd : hadamard D) : hadamard (grid A D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    calc
      _ = (A i.1 j.1 * conj (A i.1 j.1)) * (D i.2 j.2 * conj (D i.2 j.2)) := by
        simp only [grid, Matrix.of_apply, map_mul]
        ring
      _ = 1 := by rw [ha.1, hd.1, mul_one]
  · intro i
    rw [grid_gram, ha.2.1, hd.2.1, Fintype.card_prod, Nat.cast_mul]
  · intro i t ne
    rw [grid_gram]
    by_cases h : i.1 = t.1
    · have g : i.2 ≠ t.2 := fun e => ne (Prod.ext h e)
      rw [hd.2.2 _ _ g, mul_zero]
    · rw [ha.2.2 _ _ h, zero_mul]

variable [DecidableEq I] [DecidableEq J]

/-- Velocity supported where the outer row and inner column have the prescribed labels. -/
def stripe (K : Type) [Field K] (i₁ : I) (x₁ : J) :
    Matrix (I × J) (I × J) K :=
  Matrix.of fun i j => if i.1 = i₁ ∧ j.2 = x₁ then 1 else 0

theorem stripe_ordered (σ : K →+* ℂ) {A : Matrix I I ℂ} (D : Matrix J J ℂ)
    (off : OffGram A) (i₁ : I) (x₁ : J) :
    Ordered σ (grid A D) (stripe K i₁ x₁) := by
  intro i t _
  by_cases e : i.1 = t.1
  · simp [stripe, e]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  let X := stripe K i₁ x₁
  let w := D i.2 x * conj (D t.2 x) * (σ (X i (i₁,x)) - σ (X t (i₁,x)))
  calc
    _ = (∑ j, A i.1 j * conj (A t.1 j)) * w := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [grid, w, X, stripe, Matrix.of_apply, map_mul]
      ring
    _ = 0 := by rw [off _ _ e, zero_mul]

theorem grid_positive [Nontrivial I] [Nontrivial J]
    (σ : K →+* ℂ) {A : Matrix I I ℂ} (D : Matrix J J ℂ)
    (off : OffGram A) (a b : I × J) : 0 < held σ (grid A D) a b := by
  obtain ⟨i₁,hi⟩ := exists_ne a.1
  obtain ⟨x₁,hx⟩ := exists_ne b.2
  have mem : stripe K i₁ x₁ ∈ marked (space σ (grid A D)) a b := by
    rw [mem_marked]
    exact ⟨stripe_ordered σ D off i₁ x₁, by intro j; simp [stripe, Ne.symm hi],
      by intro i; simp [stripe, Ne.symm hx]⟩
  exact one_at _ (stripe K i₁ x₁) mem (i₁,a.2) (b.1,x₁) (by simp [stripe])

end BHMain.Exceptional
