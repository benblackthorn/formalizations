module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# The average squared absolute value
-/

public section

namespace ConductorDescent

universe u

/-- Mean over all embeddings, with both embeddings of each complex place. -/
@[expose]
noncomputable def conjugateMean {K : Type u} [Field K] [NumberField K] (x : K) : ℝ :=
  (∑ φ : K →+* ℂ, ‖φ x‖ ^ 2) / (Fintype.card (K →+* ℂ) : ℝ)

/-- Lower bound and rigidity for the mean of a nonzero algebraic integer. -/
@[expose]
def MeanSquare : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], ∀ x : K, IsIntegral ℤ x → x ≠ 0 →
    1 ≤ conjugateMean x ∧ (conjugateMean x = 1 ↔ ∃ n : ℕ, 0 < n ∧ x ^ n = 1)

end ConductorDescent
