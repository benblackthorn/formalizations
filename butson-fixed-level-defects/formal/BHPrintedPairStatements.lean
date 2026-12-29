module

public import BHP8ArrayGeometry
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Span.Defs
public import BHFifthRoot
public import ButsonQuinticStatements
public import Mathlib.Analysis.Real.Sqrt

public section

open scoped Butson.DisplayNumerals

/- Two separate printed conclusions. Only the ordinary powers occur here;
   P8 attaches its Fourier factor once, P12 varies the entire tuple. -/
noncomputable section

namespace BHPrintedPair.P8
open Filter
open scoped Real Topology ComplexConjugate

variable {I K : Type} [Fintype I] [Field K]

/-- Dimension over the coefficient field after fixing row and column `o`. -/
@[expose] def firstRank (σ : K →+* ℂ) (H : Matrix I I ℂ) (o : I) : ℕ :=
  Module.finrank K ↥(Submodule.span K (atFirst σ H o))

/-- The ratio has positive denominator eventually and leading term `9√(3/π) r^(-5/2)`. -/
@[expose] def share (E J : ℕ → ℕ) : Prop :=
  (∀ᶠ r in atTop, 0 < E r) ∧
    Tendsto (fun r : ℕ => (r : ℝ)^2 * Real.sqrt (r : ℝ) * ((J r : ℝ) / E r))
      atTop (𝓝 (9 * Real.sqrt (3 / π)))

/-- Leading constants for both full defects of the ordinary eighth-root powers. -/
@[expose] def bareDefects : Prop :=
  let E := fun r => fullRank Complex.ofRealHom (power r)
  let J := fun r => fullRank (Rat.castHom ℂ) (power r)
  Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((E r : ℝ) / (N r)^2))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
    Tendsto (fun r : ℕ => (r : ℝ)^3 * ((J r : ℝ) / (N r)^2))
      atTop (𝓝 (27 / (4 * π)))

/-- Common leading term of the full and dephased shares without a Fourier factor. -/
@[expose] def bareShares : Prop :=
  share (fun r => fullRank Complex.ofRealHom (power r))
    (fun r => fullRank (Rat.castHom ℂ) (power r)) ∧
  share (fun r => firstRank Complex.ofRealHom (power r) (fun _ => 0))
    (fun r => firstRank (Rat.castHom ℂ) (power r) (fun _ => 0))

/-- Full and dephased shares with one Fourier factor of order `q` at each height. -/
@[expose] def withClock (q : ℕ) [NeZero q] : Prop :=
  share (fun r => fullRank Complex.ofRealHom (attached q r))
    (fun r => fullRank (Rat.castHom ℂ) (attached q r)) ∧
  share (fun r => firstRank Complex.ofRealHom (attached q r) ((fun _ => 0), 0))
    (fun r => firstRank (Rat.castHom ℂ) (attached q r) ((fun _ => 0), 0))

/-- The eighth-root asymptotics before and after adjoining a fixed Fourier factor. -/
@[expose] def eighthRootTower : Prop :=
  bareDefects ∧ bareShares ∧ ∀ (q : ℕ) [NeZero q], 8 ∣ q → withClock q

end BHPrintedPair.P8

namespace BHPrintedPair.P12
open Filter
open scoped Topology ComplexConjugate

/-- Residue labels for the five rows within each block. -/
abbrev F := Butson.Quintic.F
/-- Outer and inner coordinates of a row or column of the quintic seed. -/
abbrev Axis := F × F
/-- Index of an ordinary tensor power, with one pair of residues per factor. -/
abbrev Word (r : ℕ) := Fin r → Axis
/-- The five independent permutations in the order-25 family. -/
abbrev Tuple := F → Equiv.Perm F

/-- Transpose zero and one only in the block with outer label one. -/
@[expose] def swapAtOne (l t : Fin 5) : Fin 5 :=
  if l = 1 then (if t = 0 then 1 else if t = 1 then 0 else t) else t

/-- The constant word at the block origin used to fix both axes. -/
@[expose] def zeroWord (r : ℕ) : Word r := fun _ => (0,0)

/-- Complex matrices on the 25 pairs of residues. -/
abbrev Array25 := Matrix Axis Axis ℂ

/-- The fifth-root block matrix with inner permutations `π`. -/
@[expose] def board (π : Tuple) : Array25 := Matrix.of fun i j =>
  root ^ (i.1*j.1 + i.2*π i.1 j.2).val

/-- The order-25 seed with a single transposition in block one. -/
@[expose] def J : Array25 := Matrix.of fun i j =>
  root ^ (i.1*j.1 + i.2*(show F from swapAtOne i.1 j.2)).val

/-- Tensor the same order-25 matrix in every position. -/
@[expose] def ordinary (A : Array25) (r : ℕ) : Matrix (Word r) (Word r) ℂ :=
  Matrix.of fun i j => ∏ t : Fin r, A (i t) (j t)

variable {K : Type} [Field K]

/-- Phase velocities satisfying the linearized row equations of the tensor power. -/
@[expose] def equations (σ : K →+* ℂ) (A : Array25) (r : ℕ) : Set (Matrix (Word r) (Word r) K) :=
  {X | ∀ i k, i ≠ k →
    (∑ j, ordinary A r i j * conj (ordinary A r k j) * (σ (X i j) - σ (X k j))) = 0}

/-- Full defect over the field embedded by `σ`. -/
@[expose] def full (σ : K →+* ℂ) (A : Array25) (r : ℕ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (equations σ A r))

/-- Defect with the zero word fixed on both axes. -/
@[expose] def markedDim (σ : K →+* ℂ) (A : Array25) (r : ℕ) : ℕ :=
  Module.finrank K ↥(Submodule.span K {X : Matrix (Word r) (Word r) K |
    X ∈ equations σ A r ∧ (∀ i, X i (zeroWord r) = 0) ∧ ∀ j, X (zeroWord r) j = 0})

/-- Absolute difference of full defects per entry of the tensor power. -/
@[expose] def density (A : Array25) (r : ℕ) : ℝ :=
  |(full Complex.ofRealHom A r : ℝ) - full (Rat.castHom ℂ) A r| / ((25 : ℝ)^r)^2

/-- The single transposition maximizes the limiting gap per entry over all permutation tuples. -/
@[expose] def maximal : Prop :=
  ∃ m : ℝ, Tendsto (density J) atTop (𝓝 m) ∧
    ∀ π : Tuple, ∃ x : ℝ, Tendsto (density (board π)) atTop (𝓝 x) ∧ x ≤ m

/-- Full real defect of the tensor power, as a real number. -/
@[expose] def R (A : Array25) (r : ℕ) : ℝ := (full Complex.ofRealHom A r : ℝ)
/-- Full rational defect of the tensor power, as a real number. -/
@[expose] def S (A : Array25) (r : ℕ) : ℝ := (full (Rat.castHom ℂ) A r : ℝ)

/-- Order of the height-`r` tensor power of an order-25 seed. -/
@[expose] def N (r : ℕ) : ℕ := 25 ^ r

/-- Proposition 12 combines both defect densities, both shares and the extremal gap. -/
@[expose] def quinticProposition : Prop :=
  Tendsto (fun r => R J r / (N r : ℝ)^2) atTop (𝓝 (1 / 10)) ∧
  Tendsto (fun r => S J r / (N r : ℝ)^2) atTop (𝓝 (1 / 6635520)) ∧
  Tendsto (fun r => S J r / R J r) atTop (𝓝 (1 / 663552)) ∧
  Tendsto (fun r => (markedDim (Rat.castHom ℂ) J r : ℝ) /
      (markedDim Complex.ofRealHom J r : ℝ)) atTop (𝓝 (1 / 663552)) ∧
  maximal

end BHPrintedPair.P12
