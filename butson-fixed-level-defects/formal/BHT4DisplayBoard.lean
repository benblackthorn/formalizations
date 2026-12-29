module

public import BHDisplayNumerals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

open scoped Butson.DisplayNumerals

noncomputable section

namespace Butson.OrderedFive.Display

/-- Residue indexing a row or column within a block of five. -/
abbrev Key := ZMod 5
/-- Block bit and residue labeling the ten positions along one axis. -/
abbrev Slot := Bool × Key

/-- Evaluate an ordered list at a residue modulo five. -/
@[expose] def five {X : Type} (x₀ x₁ x₂ x₃ x₄ : X) (j : Key) : X :=
  if j = 0 then x₀ else if j = 1 then x₁ else if j = 2 then x₂
  else if j = 3 then x₃ else x₄

/-- Fifth-root exponents for the first five rows and first five columns. -/
@[expose] def nw : Key → Key → Key :=
  five (five 0 0 0 0 0) (five 0 1 2 3 4) (five 0 2 4 1 3)
    (five 0 3 1 4 2) (five 0 4 3 2 1)

/-- Fifth-root exponents for the first five rows and last five columns. -/
@[expose] def ne : Key → Key → Key :=
  five (five 0 0 0 0 0) (five 4 0 1 2 3) (five 1 3 0 2 4)
    (five 1 4 2 0 3) (five 4 3 2 1 0)

/-- Fifth-root exponents for the last five rows and first five columns. -/
@[expose] def sw : Key → Key → Key :=
  five (five 0 3 2 2 3) (five 0 2 0 4 4) (five 0 1 3 1 0)
    (five 0 0 1 3 1) (five 0 4 4 0 2)

/-- Fifth-root exponents for the last five rows and last five columns. -/
@[expose] def se : Key → Key → Key :=
  five (five 0 1 4 4 1) (five 3 2 3 1 1) (five 2 4 3 4 2)
    (five 2 2 4 3 4) (five 3 1 1 3 2)

/-- Select the block and its exponent using the two indices. -/
@[expose] def digit (x y : Slot) : Key :=
  if x.1 then (if y.1 then se else sw) x.2 y.2
  else (if y.1 then ne else nw) x.2 y.2

/-- Exponent array of the displayed order-ten seed. -/
@[expose] def table : Matrix Slot Slot Key := Matrix.of digit

/-- Order-ten matrix obtained by taking positive fifth-root powers of the exponent array. -/
@[expose] def board : Matrix Slot Slot ℂ :=
  Matrix.of fun i j =>
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ))) ^ (table i j).val

end Butson.OrderedFive.Display
