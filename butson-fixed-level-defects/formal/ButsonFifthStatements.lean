module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Ordinary tensor powers in the profile calculations. -/

public section

namespace Butson.FifthInflation

variable {I : Type}

/-- Ordinary powers. There is no conjugation on alternate sites. -/
@[expose] noncomputable def ordinary (A : Matrix I I ℂ) (r : ℕ) :
    Matrix (Fin r → I) (Fin r → I) ℂ :=
  fun a b => ∏ s : Fin r, A (a s) (b s)

end Butson.FifthInflation
