module

public import BHT11SwapLiteral
public import BHC5LiteralClock
public import BHC5OrdinaryTrace

public section

/- Same row, column and word labels as the literal fifth-root example.
   The (3 4) exchange stays at key 4; no phase adjustment. -/
noncomputable section

open Butson.SheetMeasure
open Butson.PrimeClock (Word paired)

namespace Butson.ShiftChart.Swap.Product

/-- Physical index for the order-25 transposition matrix with its added Fourier word. -/
abbrev Index (r : ℕ) := Axis × Word 5 r

/-- Order-five Fourier matrix at the chosen positive fifth root. -/
@[expose] def fourier : Matrix F F ℂ := Matrix.of (Partial.fourier fifth)

/-- Transposition seed tensored with ordinary powers of the quintic Fourier matrix. -/
@[expose] def display (r : ℕ) : Matrix (Index r) (Index r) ℂ :=
  Matrix.of fun i j => matrix fifth i.1 j.1 * Moments.tensor r fourier i.2 j.2

theorem same (r : ℕ) : display r = paired (p := 5) (r := r) (matrix fifth) fifth := rfl

end Butson.ShiftChart.Swap.Product
