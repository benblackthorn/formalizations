module

public import ConductorDescent.Statements.Boundary
public import ConductorDescent.Statements.Cycles
public import ConductorDescent.Statements.CyclicPairs

/-!
# Prime inventories and normalization

The inventory records a missing one. The fibre counts ordered pairs
before the two row phases have been removed.
-/

public section

namespace ConductorDescent

universe u

/-- With `h` completed cycles over the prime alphabet, the row lacks just one
occurrence of `1` from the otherwise uniform inventory. -/
@[expose]
def HasPrimeInventory {G : Type u} [Fintype G] (h r : ℕ) (W : G → ℂ) : Prop :=
  IsRow r W ∧ ∀ z ∈ roots r, occurrences W z = (if z = 1 then h - 1 else h)

/-- All ordered pairs that can be phased to the given normalized pair. -/
@[expose]
def normalizationFibre {G : Type u} [Group G] [Fintype G] (k : ℕ)
    (P : (G → ℂ) × (G → ℂ)) : Set ((G → ℂ) × (G → ℂ)) :=
  {Q ∈ legendrePairs k G | ∃ a ∈ roots k, ∃ b ∈ roots k, (phase a Q.1, phase b Q.2) = P}

end ConductorDescent
