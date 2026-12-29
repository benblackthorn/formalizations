module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import BHPrintedPairStatements

public section

/- Tensor powers of the fifth-root transposition seed. The two limits and
   the two rational shares refer to this family alone. -/
noncomputable section
namespace BHP12Rates
open Filter
open scoped Topology ComplexConjugate

export BHPrintedPair.P12 (Axis Word)

export BHPrintedPair.P12 (swapAtOne root zeroWord)

/-- Single transposition of zero and one in the block with index one. -/
@[expose] def column (k s : ZMod 5) : ZMod 5 := swapAtOne k s

/-- Distinguished order-25 seed swapping zero and one in a single block. -/
@[expose] def base : Matrix Axis Axis ℂ :=
  Matrix.of fun i j => root ^ (i.2 * j.2 + j.1 * column j.2 i.1).val

/-- Tensor power of the distinguished seed with one factor for each letter. -/
@[expose] def tower (r : ℕ) : Matrix (Word r) (Word r) ℂ :=
  Matrix.of fun i j => ∏ t : Fin r, base (i t) (j t)

variable {K : Type} [Field K]

/-- All linearized row solutions for the distinguished tensor power. -/
@[expose] def rowSet (σ : K →+* ℂ) (r : ℕ) : Set (Matrix (Word r) (Word r) K) :=
  {X | ∀ i k, i ≠ k →
    (∑ j : Word r, tower r i j * conj (tower r k j) * (σ (X i j) - σ (X k j))) = 0}

/-- Row solutions vanishing on the all-zero row and column. -/
@[expose] def anchorSet (σ : K →+* ℂ) (r : ℕ) : Set (Matrix (Word r) (Word r) K) :=
  {X | X ∈ rowSet σ r ∧ (∀ i, X i (zeroWord r) = 0) ∧ ∀ j, X (zeroWord r) j = 0}

/-- Dimension of the span of all tangent solutions over the indicated field. -/
@[expose] def fullRank (σ : K →+* ℂ) (r : ℕ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (rowSet σ r))

/-- Dimension of the tangent span with the first row and column phases fixed. -/
@[expose] def firstRank (σ : K →+* ℂ) (r : ℕ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (anchorSet σ r))

open BHPrintedPair.P12 renaming N → towerOrder

/-- A dimension sequence divided by squared tensor order tends to the prescribed constant. -/
@[expose] def normalized (d : ℕ → ℕ) (c : ℝ) : Prop :=
  Tendsto (fun r : ℕ => (d r : ℝ) / (towerOrder r : ℝ)^2) atTop (𝓝 c)

/-- The rational-to-real dimension ratio tends to `1/663552`. -/
@[expose] def shareLimit (e j : ℕ → ℕ) : Prop :=
  Tendsto (fun r : ℕ => (j r : ℝ) / (e r : ℝ)) atTop (𝓝 (1 / 663552))

/-- Full defect densities and the common limiting rational share `1/663552`. -/
@[expose] def statement : Prop :=
  normalized (fullRank Complex.ofRealHom) (1 / 10) ∧
  normalized (fullRank (Rat.castHom ℂ)) (1 / 6635520) ∧
  shareLimit (fullRank Complex.ofRealHom) (fullRank (Rat.castHom ℂ)) ∧
  shareLimit (firstRank Complex.ofRealHom) (firstRank (Rat.castHom ℂ))

end BHP12Rates
end
