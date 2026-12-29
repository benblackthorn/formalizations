module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Secant slopes for the exceptional block permutation over a prime field. -/

public section

namespace Butson

/-- A single quadratic character value for all secant slopes forces an affine permutation. -/
@[expose] def SecantRigidity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ π : Equiv.Perm (ZMod p),
    (∃ ε : ℤ, ∀ x y : ZMod p, x ≠ y →
      quadraticChar (ZMod p) ((π x - π y) / (x - y)) = ε) →
    ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x, π x = a * x + b

end Butson
