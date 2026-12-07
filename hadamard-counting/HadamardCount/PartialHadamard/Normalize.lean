/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.PartialHadamardBasic
import HadamardCount.PartialHadamard.Core
public import HadamardCount.Statements.PartialHadamard

/-!
# Normalizing the first row by column signs

Multiplying each column by its first entry gives a partial Hadamard matrix with first
row `1_n`. This gives a bijection between `𝓗(t, n)` and pairs of a matrix of `𝓗(t, n)`
with first row `1_n` and a vector of column signs, so `H(t, n)` is `2^n` times the number
of matrices of `𝓗(t, n)` with first row `1_n`.
-/

public section

namespace HadamardCount.PartialHadamard

open Matrix
open scoped BigOperators

/-- Multiply column `j` of `A` by the sign of `b j`. -/
@[expose]
def columnSwitch {t n : ℕ} (A : Matrix (Fin t) (Fin n) ℤ)
    (b : Fin n → Bool) : Matrix (Fin t) (Fin n) ℤ :=
  Matrix.of (fun i j => A i j * extensionSign (b j))

@[simp] theorem columnSwitch_apply {t n : ℕ} (A : Matrix (Fin t) (Fin n) ℤ)
    (b : Fin n → Bool) (i : Fin t) (j : Fin n) :
    columnSwitch A b i j = A i j * extensionSign (b j) := rfl

theorem columnSwitch_involutive {t n : ℕ} (A : Matrix (Fin t) (Fin n) ℤ)
    (b : Fin n → Bool) : columnSwitch (columnSwitch A b) b = A := by
  ext i j
  simp [mul_assoc]

theorem columnSwitch_isPartialHadamard {t n : ℕ} {A : Matrix (Fin t) (Fin n) ℤ}
    (hA : IsPartialHadamard t n A) (b : Fin n → Bool) :
    IsPartialHadamard t n (columnSwitch A b) := by
  constructor
  · intro i j
    rcases hA.1 i j with h | h <;> rcases extensionSign_isSign (b j) with hb | hb <;>
      simp [h, hb]
  · rw [← hA.2]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, columnSwitch_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    calc
      (A i k * extensionSign (b k)) * (A j k * extensionSign (b k)) =
          A i k * A j k * (extensionSign (b k) * extensionSign (b k)) := by ring
      _ = _ := by simp

/-- The bit for column `j` is true exactly when the first-row entry in that column is `1`.
For a sign matrix, the corresponding column signs make the first row equal to `1_n`. -/
@[expose]
def firstRowBits {t n : ℕ} (ht : 0 < t) (A : Matrix (Fin t) (Fin n) ℤ) : Fin n → Bool :=
  fun j => decide (A ⟨0, ht⟩ j = 1)

theorem extensionSign_firstRowBits {t n : ℕ} (ht : 0 < t) {A : Matrix (Fin t) (Fin n) ℤ}
    (hA : IsSignMatrix t n A) (j : Fin n) :
    extensionSign (firstRowBits ht A j) = A ⟨0, ht⟩ j := by
  rcases hA ⟨0, ht⟩ j with h | h <;> simp [extensionSign, firstRowBits, h]

theorem firstRowOnes_columnSwitch {t n : ℕ} (ht : 0 < t) {A : Matrix (Fin t) (Fin n) ℤ}
    (hA : IsSignMatrix t n A) :
      firstRowOnes ht (columnSwitch A (firstRowBits ht A)) := by
  intro j
  rw [columnSwitch_apply, ← extensionSign_firstRowBits ht hA j, extensionSign_mul_self]

theorem firstRowBits_columnSwitch {t n : ℕ} (ht : 0 < t) {A : Matrix (Fin t) (Fin n) ℤ}
    (hA : firstRowOnes ht A) (b : Fin n → Bool) :
    firstRowBits ht (columnSwitch A b) = b := by
  funext j
  have hj := hA j
  cases h : b j <;> simp [firstRowBits, hj, extensionSign, h]

/-- The matrices of `𝓗(t, n)` with first row `1_n`. -/
@[expose]
noncomputable def normalizedFinset (t n : ℕ) (ht : 0 < t) :
    Finset (Matrix (Fin t) (Fin n) ℤ) := by
  classical
  exact (partialHadamardMatrices t n).filter (firstRowOnes ht)

theorem mem_normalizedFinset {t n : ℕ} (ht : 0 < t) {A : Matrix (Fin t) (Fin n) ℤ} :
    A ∈ normalizedFinset t n ht ↔ IsPartialHadamard t n A ∧ firstRowOnes ht A := by
  classical
  simp [normalizedFinset, mem_partialHadamardMatrices]

/-- Matrices of `𝓗(t, n)` with first row `1_n`, paired with a vector of column signs,
correspond one to one with `𝓗(t, n)`. -/
@[expose]
noncomputable def normalizedEquiv {t n : ℕ} (ht : 0 < t) :
    (↑(normalizedFinset t n ht) × (Fin n → Bool)) ≃ ↑(partialHadamardMatrices t n) where
  toFun q := ⟨columnSwitch q.1.val q.2,
    mem_partialHadamardMatrices.mpr
      (columnSwitch_isPartialHadamard ((mem_normalizedFinset ht).mp q.1.property).1 q.2)⟩
  invFun q :=
    let hQ := mem_partialHadamardMatrices.mp q.property
    (⟨columnSwitch q.val (firstRowBits ht q.val), (mem_normalizedFinset ht).mpr
      ⟨columnSwitch_isPartialHadamard hQ _, firstRowOnes_columnSwitch ht hQ.1⟩⟩,
      firstRowBits ht q.val)
  left_inv := by
    rintro ⟨q, b⟩
    have hq := ((mem_normalizedFinset ht).mp q.property).2
    have hb := firstRowBits_columnSwitch ht hq b
    apply Prod.ext
    · apply Subtype.ext
      change columnSwitch (columnSwitch q.val b) (firstRowBits ht (columnSwitch q.val b)) = q.val
      rw [hb, columnSwitch_involutive]
    · exact hb
  right_inv := by
    intro q
    apply Subtype.ext
    exact columnSwitch_involutive q.val (firstRowBits ht q.val)

theorem partialHadamardCount_eq_normalized {t n : ℕ} (ht : 0 < t) :
    partialHadamardCount t n = (normalizedFinset t n ht).card * 2^n := by
  classical
  have h := Fintype.card_congr (normalizedEquiv (n := n) ht).symm
  simpa [partialHadamardCount, Fintype.card_prod, Fintype.card_fun] using h

end HadamardCount.PartialHadamard
