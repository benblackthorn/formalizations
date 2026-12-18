module

public import ConductorDescent.Statements.CyclicPairs
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.Nat.Prime.Defs

/-!
# The two abelian groups of order forty-four

For a normalized row the entry orders are detected by its ratios. The equal
conductor theorem is an implication and leaves existence open.
-/

public section

namespace ConductorDescent

universe u

/-- Either abelian time group of order forty-four, up to isomorphism. -/
@[expose]
def TimeFortyFour (G : Type u) [Group G] : Prop :=
  Nonempty (G ≃* (CyclicTime 4 × CyclicTime 11)) ∨
  Nonempty (G ≃* ((CyclicTime 2 × CyclicTime 2) × CyclicTime 11))

/-- On either abelian time group of order forty-four the conductors of
a normalized pair over a common odd prime-power alphabet agree. -/
@[expose]
def EqualConductorsAtFortyFour : Prop :=
  ∀ (p a : ℕ) (G : Type u) [Group G] [Fintype G],
    p.Prime → Odd p → 1 ≤ a → TimeFortyFour G →
    ∀ A B : G → ℂ, (A, B) ∈ normalizedPairs (p ^ a) G →
      rowConductor A = rowConductor B

end ConductorDescent
