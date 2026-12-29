module

public import RFT31LastIndices

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open HalfGuard AnchorSlot

/-- A homogeneous witness is the case f=g. -/
abbrev mark8 (f g k : Label) : ZMod 8 :=
  4 + (if k = f then 2 else 0) + (if k = g then 6 else 0)

/-- Existence of an admissible modulo-eight table with the prescribed marked columns. -/
@[expose] def selected (p a : ℕ) : Prop :=
  ∃ d : ℕ → ZMod 8, admissible d ∧ d 0 = 4 ∧
    ∃ f g : Label, ∀ k, col d p a k = mark8 f g k

/-- Marked-column condition for all 29 starts and all fifteen parameter choices. -/
@[expose] def pass29 : Prop :=
  ∀ (i : Fin 29) (j : Fin 3) (z : Fin 5), selected (word i false) (parameter j z)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
