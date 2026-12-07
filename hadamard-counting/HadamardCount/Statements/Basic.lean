/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Integer matrices, Gram matrices and the two caps

The objects that the statements of Sections 3 to 5 share: the integer matrices
`ZMat t n`, the Gram matrix `rowGram A = A Aᵀ`, the set `realizations t n G` of
realizations of `G` and its size, the sign matrices and the sign realizations of `G`,
`logCount a = log max(1, a)`, the per-row cap `G i i ≤ K² n` and the trace cap
`0 ≤ tr G ≤ K² n²`.
-/

public section

namespace HadamardCount

/-- Integer matrices with `m` rows and `n` columns. -/
abbrev ZMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

/-- The Gram matrix `A Aᵀ` of the rows of `A`. -/
@[expose]
def rowGram {m n : ℕ} (A : ZMat m n) : ZMat m m := A * A.transpose

/-- The set `𝒜(G; t, n)` of realizations of `G`: the `t × n` integer matrices `A` with
`A Aᵀ = G`. -/
@[expose]
def realizations (t n : ℕ) (G : ZMat t t) : Set (ZMat t n) := {A | rowGram A = G}

/-- The number `|𝒜(G; t, n)|` of realizations of `G`. -/
@[expose]
noncomputable def realizationCount (t n : ℕ) (G : ZMat t t) : ℕ := (realizations t n G).ncard

/-- The quantity `log max(1, a)`. -/
@[expose]
noncomputable def logCount (a : ℕ) : ℝ := Real.log (max 1 (a : ℝ))

/-- The per-row cap: `G i i ≤ K² n` for every `i`. -/
@[expose]
def PerRowCap {t : ℕ} (n : ℕ) (G : ZMat t t) (K : ℝ) : Prop :=
  ∀ i, (G i i : ℝ) ≤ K^2 * (n : ℝ)

/-- The trace cap: `0 ≤ tr G ≤ K² n²`. -/
@[expose]
def TraceCap {t : ℕ} (n : ℕ) (G : ZMat t t) (K : ℝ) : Prop :=
  0 ≤ Matrix.trace G ∧ ((Matrix.trace G : ℤ) : ℝ) ≤ K^2*(n:ℝ)^2

/-- A `t × n` integer matrix is a sign matrix if every entry is `1` or `-1`. -/
@[expose]
def IsSignMatrix (t n : ℕ) (M : Matrix (Fin t) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

/-- The sign realizations of `G`: realizations whose entries are all `1` or `-1`. -/
@[expose]
def signRealizations (t n : ℕ) (G : ZMat t t) : Set (ZMat t n) :=
  {A | rowGram A = G ∧ IsSignMatrix t n A}

end HadamardCount
