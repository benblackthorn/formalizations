module

public import BHMainExceptionalUnits

public section

noncomputable section

namespace BHMain.Exceptional
open BHT11Amplify BHT11Levels
open scoped ComplexConjugate BigOperators

variable {I : Type} [Fintype I]

/-- Entrywise conjugate used as the second factor of a paired tensor. -/
@[expose] def bar (H : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => conj (H i j)

variable {k : ℕ}

end BHMain.Exceptional
