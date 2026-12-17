module

public import PolynomialSums

/-! Read-once coordinate programs from distinct residual functions. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- Fix the first `p` bits of `f` to `x`. The residual function takes the last `t` bits
in their original order. Either block can be empty. -/
@[expose] def suffixResidual (p t : ℕ) (f : V (p + t) → F) (x : V p) (y : V t) : F :=
  f (Fin.append x y)

/-- If fixing the first `p` bits leaves at most `2 ^ H` distinct functions of the last
`t` bits, a read-once coordinate program computes `f` exactly with at most
`2 ^ p + 2 ^ (H + t)` internal vertices. The bound includes `p = 0`, `t = 0` and `H = 0`. -/
@[expose] def CoordinateProgramOfResiduals : Prop :=
  ∀ (p t H : ℕ) (f : V (p + t) → F),
    Nat.card (Set.range (suffixResidual p t f)) ≤ 2 ^ H →
    ∃ (s : ℕ) (P : Program (p + t) s),
      P.IsCoordinate ∧ P.run = f ∧ s ≤ 2 ^ p + 2 ^ (H + t)

end PolynomialSums
