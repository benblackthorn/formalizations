module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import BHPrintedPairStatements

public section

/- A concrete, D-free block law. The distinguished matrix and every
   competitor use the same ordered axes and ordinary tensor powers. -/
noncomputable section

namespace BHP12Maximum
open Filter Topology
open scoped ComplexConjugate

export BHPrintedPair.P12 (F Axis Word Tuple)

export BHPrintedPair.P12 (swapAtOne root zeroWord)

/-- Distinguished family with a single transposition in block one. -/
@[expose] def distinguished (k s : F) : F := swapAtOne k s

/-- Read the block permutations of the tuple as a two-variable function. -/
@[expose] def column (π : Tuple) (k s : F) : F := π k s

/-- Order-25 seed with the block index second in each column pair. -/
@[expose] def base (f : F → F → F) : Matrix Axis Axis ℂ :=
  Matrix.of fun i j => root ^ (i.2 * j.2 + j.1 * f j.2 i.1).val

/-- Ordinary tensor power obtained by multiplying entries at corresponding letters. -/
@[expose] def tower (f : F → F → F) (r : ℕ) : Matrix (Word r) (Word r) ℂ :=
  Matrix.of fun i j => ∏ t : Fin r, base f (i t) (j t)

variable {K : Type} [Field K]

/-- Solutions of all ordered linearized row equations for this block family. -/
@[expose] def rowSet (σ : K →+* ℂ) (f : F → F → F) (r : ℕ) : Set (Matrix (Word r) (Word r) K) :=
  {X | ∀ i k, i ≠ k →
    (∑ j : Word r, tower f r i j * conj (tower f r k j) * (σ (X i j) - σ (X k j))) = 0}

/-- Tangent solutions vanishing at the all-zero row and column words. -/
@[expose] def anchorSet (σ : K →+* ℂ) (f : F → F → F) (r : ℕ) : Set (Matrix (Word r) (Word r) K) :=
  {X | X ∈ rowSet σ f r ∧ (∀ i, X i (zeroWord r) = 0) ∧ ∀ j, X (zeroWord r) j = 0}

/-- Full tangent dimension for the coefficient field under the given embedding. -/
@[expose] def fullRank (σ : K →+* ℂ) (f : F → F → F) (r : ℕ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (rowSet σ f r))

/-- Tangent dimension after dephasing at the all-zero word. -/
@[expose] def firstRank (σ : K →+* ℂ) (f : F → F → F) (r : ℕ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (anchorSet σ f r))

/-- Absolute defect difference divided by squared order for a given block family. -/
@[expose] def fullGap (f : F → F → F) (r : ℕ) : ℝ :=
  |(fullRank Complex.ofRealHom f r : ℝ) - fullRank (Rat.castHom ℂ) f r| / ((25:ℝ)^r)^2

/-- The distinguished tuple maximizes the limiting gap density among all five-block tuples. -/
@[expose] def comparison : Prop :=
  ∃ m : ℝ, Tendsto (fullGap distinguished) atTop (𝓝 m) ∧
    ∀ π : Tuple, ∃ x : ℝ, Tendsto (fullGap (column π)) atTop (𝓝 x) ∧ x ≤ m

end BHP12Maximum
