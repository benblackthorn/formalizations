module

import BHP3StackCharacters

public import BHLinearDephase
public import BHP3LevelActual

public section

/- Read the actual anchored arrays rather than a quotient or the
complex tangent with its scalars restricted. -/
namespace BHP3Rect.Level
open scoped ComplexConjugate
open Stack Butson.LinearDephase

variable {K I : Type} [Field K] [Fintype I] (χ : Phase ℂ) (A : I → I → F)

theorem anchored_entries (σ : K →+* ℂ) (a : I) (X : Matrix I I K) :
    X ∈ tangent σ χ A ⊓ anchored K a ↔
      (∀ i k, i ≠ k → (∑ j : I, entries χ A i j * conj (entries χ A k j) *
        (σ (X i j) - σ (X k j))) = 0) ∧
      (∀ i, X i a = 0) ∧ ∀ j, X a j = 0 := by
  change (X ∈ tangent σ χ A ∧ (∀ i, X i a = 0) ∧ ∀ j, X a j = 0) ↔ _
  rw [literal_tangent]; rfl

end BHP3Rect.Level
