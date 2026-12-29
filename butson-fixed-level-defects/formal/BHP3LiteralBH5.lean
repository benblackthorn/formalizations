module

public import Mathlib.Analysis.Complex.Basic

public section

namespace BHP3Rect.Level
open scoped ComplexConjugate

variable {I : Type}

variable [Fintype I] [DecidableEq I]

/-- Hadamard row Gram and unimodular entries that are fifth roots of unity. -/
@[expose] def BH5 (H : Matrix I I ℂ) : Prop :=
  (∀ i j, H i j * conj (H i j) = 1) ∧
  (∀ i k, (∑ t : I, H i t * conj (H k t)) =
    if i = k then (Fintype.card I : ℂ) else 0) ∧
  ∀ i j, H i j ^ 5 = 1

end BHP3Rect.Level
