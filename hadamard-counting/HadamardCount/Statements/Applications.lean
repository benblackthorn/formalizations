/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Basic

/-!
# Statements of the four counts of Section 3.3

Weighing matrices of order `n` and weight `k`, conference matrices of order `n`,
`v × v` incidence matrices and point-labelled symmetric designs on `v` points, and one
`Prop` for the bound on each count:

* `WeighingMatrixCountBound`: `log max(1, count) ≤ C n² / log(3n)` for `n ≥ 1` and every
  weight.
* `ConferenceMatrixCountBound`: `log max(1, count) ≤ C n² / log(3n)` for `n ≥ 1`.
* `IncidenceMatrixCountBound`: `log₂ max(1, count) ≤ C v² / log v` for `v ≥ 2`.
* `SymmetricDesignCountBound`: `log₂ max(1, count) ≤ C v² / log v` for `v ≥ 2`.

The counts are labelled: matrices that differ in an entry count separately.
-/

public section

namespace HadamardCount.Counting

/-- `x` is `-1`, `0` or `1`. -/
@[expose]
def ternaryEntry (x : ℤ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

/-- The weighing matrices of order `n` and weight `k`: ternary matrices `A` with
`A Aᵀ = k I_n` and `k` nonzero entries in every row. -/
@[expose]
def weighingMatrices (n k : ℕ) : Set (ZMat n n) :=
  {A | rowGram A = (k:ℤ) • (1 : ZMat n n) ∧ (∀ i j, ternaryEntry (A i j)) ∧
    ∀ i, (Finset.univ.filter fun j => A i j ≠ 0).card = k}

/-- The conference matrices of order `n`: ternary matrices `C` with zero diagonal and
`C Cᵀ = (n - 1) I_n`. -/
@[expose]
def conferenceMatrices (n : ℕ) : Set (ZMat n n) :=
  {A | rowGram A = ((n-1:ℕ):ℤ) • (1 : ZMat n n) ∧
    (∀ i j, ternaryEntry (A i j)) ∧ ∀ i, A i i = 0}

/-- The Gram matrix `(k - l) I_v + l J_v`, with `k` on the diagonal and `l` elsewhere. -/
@[expose]
def incidenceGram (v k l : ℕ) : ZMat v v :=
  fun i j => if i=j then (k:ℤ) else (l:ℤ)

/-- The `v × v` incidence matrices: `0`/`1` matrices whose Gram matrix has `k` on the diagonal
and `l` elsewhere, for some `k, l ≤ v`. -/
@[expose]
def designIncidenceMatrices (v : ℕ) : Set (ZMat v v) :=
  {N | (∀ i j, N i j=0 ∨ N i j=1) ∧
    ∃ k l : Fin (v+1), rowGram N=incidenceGram v k.val l.val}

/-- The point-labelled symmetric designs on `v` points: sets of `v` blocks of size `k ≥ 2`
such that every pair of distinct points lies in exactly `l > 0` blocks. -/
@[expose]
def pointLabelledSymmetricDesigns (v : ℕ) : Set (Finset (Finset (Fin v))) :=
  {B | B.card = v ∧ ∃ k l : ℕ, 2 ≤ k ∧ 0 < l ∧
    (∀ b ∈ B, b.card = k) ∧ ∀ i j : Fin v, i ≠ j →
      (B.filter (fun b => i ∈ b ∧ j ∈ b)).card = l}

/-- The bound of Section 3.3 on weighing matrices: `log max(1, count) ≤ C n² / log(3n)` for
every `n ≥ 1` and every weight `k`, with an absolute constant `C`. -/
@[expose]
def WeighingMatrixCountBound : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1≤n → ∀ k : ℕ,
    logCount (weighingMatrices n k).ncard ≤ C*(n:ℝ)^2/Real.log (3*(n:ℝ))

/-- The bound of Section 3.3 on conference matrices: `log max(1, count) ≤ C n² / log(3n)` for
every `n ≥ 1`, with an absolute constant `C`. -/
@[expose]
def ConferenceMatrixCountBound : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1≤n →
    logCount (conferenceMatrices n).ncard ≤ C*(n:ℝ)^2/Real.log (3*(n:ℝ))

/-- The bound of Section 3.3 on incidence matrices: `log₂ max(1, count) ≤ C v² / log v` for
every `v ≥ 2`, with an absolute constant `C`. -/
@[expose]
def IncidenceMatrixCountBound : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ v : ℕ, 2≤v →
    logCount (designIncidenceMatrices v).ncard / Real.log 2 ≤ C*(v:ℝ)^2/Real.log (v:ℝ)

/-- The bound of Section 3.3 on point-labelled symmetric designs:
`log₂ max(1, count) ≤ C v² / log v` for every `v ≥ 2`, with an absolute constant `C`. -/
@[expose]
def SymmetricDesignCountBound : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ v : ℕ, 2≤v →
    logCount (pointLabelledSymmetricDesigns v).ncard/Real.log 2 ≤ C*(v:ℝ)^2/Real.log (v:ℝ)

end HadamardCount.Counting
