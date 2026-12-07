/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Core
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Sign matrices, Hadamard matrices and their counts

The finite set of `t × n` sign matrices (`signMatrixFinset`, the images of the tuples of
Boolean words under `matrixOfWords`) has `2^{tn}` elements, so the set of sign realizations
of an integer Gram matrix `G` is finite with at most `2^{tn}` elements. An integer matrix
satisfies Mathlib's `Matrix.IsHadamard` if and only if it is a sign matrix with
`M Mᵀ = n I`, so `H(n)` (`hadamardCount`, defined in `HadamardCount.Statements.Counting`) is
the number of sign realizations of `n I`. `H(2) = 8`, and `H(4) > 0` by a Hadamard matrix of
order four.
-/

public section

namespace HadamardCount

open Matrix
open PartialHadamard (matrixOfWords matrixOfWords_injective matrixOfWords_sign
  exists_matrixOfWords)

/-- The finite set of all `t × n` sign matrices: the images of the tuples of Boolean words. -/
@[expose]
def signMatrixFinset (t n : ℕ) : Finset (Matrix (Fin t) (Fin n) ℤ) :=
  Finset.univ.image matrixOfWords

/-- An `n × n` integer matrix is a Hadamard matrix (`Matrix.IsHadamard`) if and only if it
is a sign matrix with `M * Mᵀ = n • 1`. Mathlib's predicate also asks for `Mᵀ * M = n • 1`,
which follows over `ℤ`. -/
theorem isHadamard_iff_isSignMatrix_and_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    Matrix.IsHadamard M ↔
      IsSignMatrix n n M ∧ M * Mᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  symm
  constructor
  · rintro ⟨hentries, hgram⟩
    cases n with
    | zero =>
      exact ⟨fun i => Fin.elim0 i, Matrix.ext fun i => Fin.elim0 i,
        Matrix.ext fun i => Fin.elim0 i⟩
    | succ n =>
      apply Matrix.IsHadamard.of_mul_conjTranspose
      · intro i j
        rw [Unitary.mem_iff_star_mul_self, star_trivial, mul_self_eq_one_iff]
        exact hentries i j
      · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using hgram
      · exact IsRegular.of_ne_zero (by rw [Fintype.card_fin]; exact_mod_cast Nat.succ_ne_zero n)
  · intro h
    refine ⟨fun i j => ?_, ?_⟩
    · simpa only [Unitary.mem_iff_star_mul_self, star_trivial, mul_self_eq_one_iff]
        using h.apply_mem i j
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin]
        using h.mul_conjTranspose

theorem mem_signMatrixFinset {t n : ℕ} {M : Matrix (Fin t) (Fin n) ℤ} :
    M ∈ signMatrixFinset t n ↔ IsSignMatrix t n M := by
  constructor
  · intro hM
    rcases Finset.mem_image.mp hM with ⟨b, _, rfl⟩
    exact matrixOfWords_sign b
  · intro hM
    obtain ⟨b, rfl⟩ := exists_matrixOfWords M hM
    exact Finset.mem_image_of_mem _ (Finset.mem_univ b)

theorem card_signMatrixFinset (t n : ℕ) : (signMatrixFinset t n).card = 2 ^ (t * n) := by
  rw [signMatrixFinset, Finset.card_image_of_injective _ matrixOfWords_injective,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, mul_comm]

/-- The sign realizations of `G` are the sign matrices with Gram matrix `G`. -/
theorem signRealizations_eq_filter (t n : ℕ) (G : ZMat t t) :
    signRealizations t n G = ↑((signMatrixFinset t n).filter (fun M => rowGram M = G)) := by
  ext M
  simp [signRealizations, mem_signMatrixFinset, and_comm]

theorem signRealizations_finite (t n : ℕ) (G : ZMat t t) : (signRealizations t n G).Finite := by
  rw [signRealizations_eq_filter]
  exact Finset.finite_toSet _

/-- `G` has at most `2^{tn}` sign realizations of size `t × n`. -/
theorem signRealizations_ncard_le (t n : ℕ) (G : ZMat t t) :
    (signRealizations t n G).ncard ≤ 2 ^ (t * n) := by
  rw [signRealizations_eq_filter, Set.ncard_coe_finset]
  exact (Finset.card_filter_le _ _).trans (card_signMatrixFinset t n).le

/-- `H(n)` is the number of sign realizations of `n I`. -/
theorem hadamardCount_eq_ncard_signRealizations (n : ℕ) :
    hadamardCount n = (signRealizations n n ((n : ℤ) • (1 : ZMat n n))).ncard := by
  rw [hadamardCount]
  congr 1
  ext M
  change Matrix.IsHadamard M ↔ rowGram M = _ ∧ IsSignMatrix n n M
  rw [isHadamard_iff_isSignMatrix_and_mul_transpose, and_comm]
  rfl

open PartialHadamard (extensionSign extensionSign_isSign) in
theorem hadamardCount_two : hadamardCount 2 = 8 := by
  rw [hadamardCount_eq_ncard_signRealizations]
  let S := signRealizations 2 2 (((2 : ℕ) : ℤ) • (1 : ZMat 2 2))
  let e : (Bool × Bool × Bool) ≃ S := {
    toFun := fun ⟨a, b, c⟩ =>
      let d : ℤ := -(extensionSign a * extensionSign b * extensionSign c)
      ⟨!![extensionSign a, extensionSign b; extensionSign c, d], by
        constructor
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [rowGram, Matrix.mul_apply, Fin.sum_univ_two, d] <;>
            cases a <;> cases b <;> cases c <;> simp [extensionSign]
        · intro i j
          fin_cases i <;> fin_cases j
          · exact extensionSign_isSign a
          · exact extensionSign_isSign b
          · exact extensionSign_isSign c
          · cases a <;> cases b <;> cases c <;> simp [d, extensionSign]⟩
    invFun := fun M =>
      (decide (M.1 0 0 = 1), decide (M.1 0 1 = 1), decide (M.1 1 0 = 1))
    left_inv := fun ⟨a, b, c⟩ => by
      cases a <;> cases b <;> cases c <;> simp [extensionSign]
    right_inv := fun ⟨M, hM⟩ => by
      apply Subtype.ext
      rcases hM with ⟨hgram, hsign⟩
      have h00 := hsign 0 0
      have h01 := hsign 0 1
      have h10 := hsign 1 0
      have h11 := hsign 1 1
      have horth : M 0 0 * M 1 0 + M 0 1 * M 1 1 = 0 := by
        have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 1) hgram
        simpa [rowGram, Matrix.mul_apply, Fin.sum_univ_two] using h
      ext i j
      fin_cases i <;> fin_cases j <;>
        rcases h00 with h0 | h0 <;> rcases h01 with h1 | h1 <;>
        rcases h10 with h2 | h2 <;> rcases h11 with h3 | h3 <;>
        simp [extensionSign, h0, h1, h2, h3] at horth ⊢
  }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  decide

/-- A Hadamard matrix of order two. -/
@[expose]
def hadamardMatrix2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

/-- The Sylvester Hadamard matrix of order four. -/
@[expose]
def hadamardMatrix4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1;
     1, -1, 1, -1;
     1, 1, -1, -1;
     1, -1, -1, 1]

theorem isHadamard_hadamardMatrix2 : Matrix.IsHadamard hadamardMatrix2 := by
  rw [isHadamard_iff_isSignMatrix_and_mul_transpose]
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hadamardMatrix2]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamardMatrix2, Matrix.mul_apply, Fin.sum_univ_two]

theorem isHadamard_hadamardMatrix4 : Matrix.IsHadamard hadamardMatrix4 := by
  rw [isHadamard_iff_isSignMatrix_and_mul_transpose]
  have hval : ∀ i j : Fin 4, hadamardMatrix4 i j =
      if ((i.val / 2) * (j.val / 2) + (i.val % 2) * (j.val % 2)) % 2 = 0 then (1 : ℤ) else -1 :=
        by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · intro i j
    rw [hval i j]
    split_ifs <;> simp
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, hval,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> decide

theorem hadamardCount_pos_four : 0 < hadamardCount 4 := by
  rw [hadamardCount_eq_ncard_signRealizations, Set.ncard_pos (signRealizations_finite 4 4 _)]
  obtain ⟨hsign, hgram⟩ :=
    (isHadamard_iff_isSignMatrix_and_mul_transpose hadamardMatrix4).mp isHadamard_hadamardMatrix4
  exact ⟨hadamardMatrix4, hgram, hsign⟩

end HadamardCount
