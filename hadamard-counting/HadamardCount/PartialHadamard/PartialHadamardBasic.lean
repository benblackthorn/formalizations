/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
import HadamardCount.PartialHadamard.Core
import Mathlib.Data.Fintype.BigOperators

/-!
# Partial Hadamard matrices and Theorem 4.4(1)

Facts about the set `𝓗(t, n)` of `t × n` partial Hadamard matrices, listed through their
sign words, and its size `H(t, n)`: `H(1, n) = 2^n`, `H(t, n) ≤ 2^(tn)`, and
Theorem 4.4(1): two orthogonal sign rows of length `n` force `2 ∣ n`, and three force
`4 ∣ n`.
-/

public section

namespace HadamardCount.PartialHadamard

open Matrix
open scoped BigOperators

theorem mem_partialHadamardMatrices {t n : ℕ} {A : Matrix (Fin t) (Fin n) ℤ} :
    A ∈ partialHadamardMatrices t n ↔ IsPartialHadamard t n A := by
  classical
  constructor
  · intro hm
    obtain ⟨b, hb, hA⟩ := Finset.mem_image.mp hm
    rw [← hA]
    exact (Finset.mem_filter.mp hb).2
  · intro hA
    obtain ⟨b, rfl⟩ := exists_matrixOfWords A hA.1
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, rfl⟩

private theorem card_word_matrices (t n : ℕ) : Fintype.card (Fin t → Fin n → Bool) =
    2^(t*n) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, Nat.mul_comm]

theorem partialHadamardCount_le_two_pow (t n : ℕ) :
    partialHadamardCount t n ≤ 2^(t*n) := by
  classical
  rw [partialHadamardCount, partialHadamardMatrices,
    Finset.card_image_of_injective _ matrixOfWords_injective]
  exact (Finset.card_filter_le _ _).trans_eq ((Finset.card_univ).trans (card_word_matrices t n))

theorem partialHadamardCount_one (n : ℕ) : partialHadamardCount 1 n = 2^n := by
  classical
  rw [partialHadamardCount, partialHadamardMatrices,
    Finset.card_image_of_injective _ matrixOfWords_injective]
  rw [Finset.filter_eq_self.mpr (show ∀ b ∈ (Finset.univ : Finset (Fin 1 → Fin n → Bool)),
      IsPartialHadamard 1 n (matrixOfWords b) from ?_)]
  · simp only [Finset.card_univ, card_word_matrices, one_mul]
  · intro b _
    refine ⟨matrixOfWords_sign b, ?_⟩
    ext i j
    have he : i = j := Subsingleton.elim _ _
    subst j
    simp [Matrix.mul_apply]

theorem offdiag_row_dot_eq_zero {t n : ℕ} {A : Matrix (Fin t) (Fin n) ℤ}
    (hA : IsPartialHadamard t n A) {i l : Fin t} (hi : i ≠ l) :
    (∑ j, A i j * A l j) = 0 := by
  have h := congrArg (fun M : Matrix (Fin t) (Fin t) ℤ => M i l) hA.2
  simpa [Matrix.mul_apply, Matrix.one_apply, hi] using h

theorem two_dvd_of_two_rows {t n : ℕ} (ht : 2 ≤ t)
    {A : Matrix (Fin t) (Fin n) ℤ} (hA : IsPartialHadamard t n A) : 2 ∣ n := by
  let i : Fin t := ⟨0, by omega⟩
  let l : Fin t := ⟨1, by omega⟩
  have hne : i ≠ l := by
    intro h
    have he := congrArg Fin.val h
    norm_num [i, l] at he
  let f : Fin n → ℤ := fun j => if A i j * A l j = 1 then 1 else 0
  have hf (j : Fin n) : 1 + A i j * A l j = 2 * f j := by
    rcases hA.1 i j with hi | hi <;> rcases hA.1 l j with hl | hl <;>
      norm_num [f, hi, hl]
  have hsum : (∑ j, (1 + A i j * A l j)) = ∑ j, 2 * f j :=
    Finset.sum_congr rfl (fun j _ => hf j)
  rw [Finset.sum_add_distrib, offdiag_row_dot_eq_zero hA hne, add_zero,
    ← Finset.mul_sum] at hsum
  have hcast : (n : ℤ) = 2 * ∑ j, f j := by simpa using hsum
  exact_mod_cast (show (2 : ℤ) ∣ (n : ℤ) from ⟨∑ j, f j, hcast⟩)

theorem four_dvd_of_three_rows {t n : ℕ} (ht : 3 ≤ t)
    {A : Matrix (Fin t) (Fin n) ℤ} (hA : IsPartialHadamard t n A) : 4 ∣ n := by
  let i : Fin t := ⟨0, by omega⟩
  let l : Fin t := ⟨1, by omega⟩
  let m : Fin t := ⟨2, by omega⟩
  have hil : i ≠ l := by
    intro h
    have he := congrArg Fin.val h
    norm_num [i, l] at he
  have him : i ≠ m := by
    intro h
    have he := congrArg Fin.val h
    norm_num [i, m] at he
  have hlm : l ≠ m := by
    intro h
    have he := congrArg Fin.val h
    norm_num [l, m] at he
  let f : Fin n → ℤ := fun j =>
    if A i j * A l j = 1 ∧ A i j * A m j = 1 then 1 else 0
  have hf (j : Fin n) :
      1 + A i j * A l j + A i j * A m j + A l j * A m j = 4 * f j := by
    rcases hA.1 i j with hi | hi <;>
      rcases hA.1 l j with hl | hl <;>
      rcases hA.1 m j with hm | hm <;>
      norm_num [f, hi, hl, hm]
  have hsum :
      (∑ j, (1 + A i j * A l j + A i j * A m j + A l j * A m j)) = ∑ j, 4 * f j :=
    Finset.sum_congr rfl (fun j _ => hf j)
  simp only [Finset.sum_add_distrib, offdiag_row_dot_eq_zero hA hil,
    offdiag_row_dot_eq_zero hA him, offdiag_row_dot_eq_zero hA hlm, add_zero] at hsum
  rw [← Finset.mul_sum] at hsum
  have hcast : (n : ℤ) = 4 * ∑ j, f j := by simpa using hsum
  exact_mod_cast (show (4 : ℤ) ∣ (n : ℤ) from ⟨∑ j, f j, hcast⟩)

/-- Theorem 4.4(1): `H(2, n) = 0` if `2 ∤ n`, and `H(t, n) = 0` for every `t ≥ 3` if
`4 ∤ n`. -/
theorem partial_hadamard_count_divisibility (n : ℕ) :
    (¬ (2 ∣ n) → partialHadamardCount 2 n = 0) ∧
    (∀ t : ℕ, 3 ≤ t → ¬ (4 ∣ n) → partialHadamardCount t n = 0) := by
  constructor
  · intro hn
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    exact hn (two_dvd_of_two_rows (t := 2) le_rfl (mem_partialHadamardMatrices.mp hA))
  · intro t ht hn
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    exact hn (four_dvd_of_three_rows ht (mem_partialHadamardMatrices.mp hA))

end HadamardCount.PartialHadamard
