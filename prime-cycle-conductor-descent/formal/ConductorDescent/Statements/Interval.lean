module

public import ConductorDescent.Statements.PhaseFibre

/-!
# Cardinality of a normalization fibre
-/

public section

namespace ConductorDescent

universe u

/-- Each normalized pair accounts for exactly `k²` ordered pairs before normalization. -/
@[expose]
def NormalizationFibres : Prop :=
  ∀ (k : ℕ) (G : Type u) [Group G] [Fintype G], 0 < k → 1 < Fintype.card G →
    ∀ P ∈ normalizedPairs k G, (normalizationFibre k P).encard = ↑(k ^ 2)

end ConductorDescent
