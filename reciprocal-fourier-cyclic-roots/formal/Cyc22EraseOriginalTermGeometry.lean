module

public import Cyc22LengthTerms
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

open scoped BigOperators Classical

noncomputable section

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt

open Cyc22.LengthInterface

/-- Alternating rank shortfall of the chosen Fourier submatrix. -/
@[expose] def defectTerm (q : ℂ) (U V : Finset G) : ℤ :=
  (-1 : ℤ)^(U.card + V.card) *
    (((min U.card V.card : ℕ) : ℤ) - ((subFourier q U V).rank : ℤ))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
