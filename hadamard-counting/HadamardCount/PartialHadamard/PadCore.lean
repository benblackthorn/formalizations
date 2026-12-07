/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.PartialHadamardBasic

/-!
# Padding a partial Hadamard matrix by copies of its first row

For `0 < t ≤ n`, repeating the first row extends a `t × n` matrix to an `n × n` matrix,
injectively. For a partial Hadamard matrix the result is a sign matrix whose Gram depends
only on `t` and `n`.
-/

public section

namespace HadamardCount.PartialHadamard

open Matrix
open scoped BigOperators

/-- The source row for each position in a matrix padded by copies of its first row. -/
@[expose]
def padByFirstRowIndex {t n : ℕ} (ht : 0 < t) (i : Fin n) : Fin t :=
  if hi : i.val < t then ⟨i.val, hi⟩ else ⟨0, ht⟩

/-- The `n × n` matrix whose row `i` is row `i` of `A` for `i < t` and the first row of `A`
otherwise. -/
@[expose]
def padByFirstRow {t n : ℕ} (ht : 0 < t) (A : Matrix (Fin t) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of (fun i j => A (padByFirstRowIndex ht i) j)

/-- The Gram of a padded `t × n` partial Hadamard matrix: entry `n` where rows `i` and `j`
are copies of the same row of `A`, and `0` elsewhere. -/
@[expose]
def paddedGram (t n : ℕ) (ht : 0 < t) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of (fun i j =>
    if padByFirstRowIndex (n := n) ht i = padByFirstRowIndex ht j then (n : ℤ) else 0)

theorem padByFirstRow_injective {t n : ℕ} (ht : 0 < t) (htn : t ≤ n) :
    Function.Injective (padByFirstRow (n := n) ht) := by
  intro A B h
  ext i j
  let ii : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt htn⟩
  have hpad : padByFirstRowIndex ht ii = i := by
    apply Fin.ext
    simp [padByFirstRowIndex, ii, i.isLt]
  simpa [padByFirstRow, hpad] using
    congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M ii j) h

theorem padByFirstRow_isSign {t n : ℕ} (ht : 0 < t) {A : Matrix (Fin t) (Fin n) ℤ}
    (hA : IsPartialHadamard t n A) (i j : Fin n) :
    padByFirstRow ht A i j = 1 ∨ padByFirstRow ht A i j = -1 :=
  hA.1 (padByFirstRowIndex ht i) j

theorem padByFirstRow_gram {t n : ℕ} (ht : 0 < t) {A : Matrix (Fin t) (Fin n) ℤ}
    (hA : IsPartialHadamard t n A) :
    padByFirstRow ht A * (padByFirstRow ht A)ᵀ = paddedGram t n ht := by
  ext i j
  have h := congrArg
    (fun M : Matrix (Fin t) (Fin t) ℤ =>
      M (padByFirstRowIndex ht i) (padByFirstRowIndex ht j)) hA.2
  by_cases hij : padByFirstRowIndex ht i = padByFirstRowIndex ht j <;>
    simpa [padByFirstRow, paddedGram, Matrix.mul_apply, Matrix.one_apply, hij] using h

end HadamardCount.PartialHadamard
