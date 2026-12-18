module

public import ConductorDescent.Statements.Cycles
public import Mathlib.Data.Nat.Prime.Defs

/-!
# One row of length forty-four

For a normalized row the entry orders are detected by its ratios.
-/

public section

namespace ConductorDescent

universe u

/-- At order forty-four a row of sum −1 over a power of an odd prime p
completes to forty-five terms. The prime p must be three or five.
The conductor is precisely the least sufficient power. -/
@[expose]
def RowAtFortyFour : Prop :=
  ∀ (p a : ℕ) (G : Type u) [Fintype G],
    p.Prime → Odd p → 1 ≤ a → Fintype.card G = 44 →
    ∀ W : G → ℂ, IsRow (p ^ a) W → rowSum W = -1 →
      (p = 3 ∨ p = 5) ∧ SplitsIntoCycles (45 / p) p (completedRow W) ∧
      (∀ x, ∃ z : ↥(ratioGroup W), ((z : ℂˣ) : ℂ) = W x) ∧
      ∃ b : ℕ, 1 ≤ b ∧ b ≤ a ∧ rowConductor W = p ^ b ∧
        ∀ j : ℕ, IsRow (p ^ j) W ↔ b ≤ j

end ConductorDescent
