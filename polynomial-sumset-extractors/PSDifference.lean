module

public import PolynomialSums

/-! First differences of binary polynomials. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- A first difference in any direction takes degree at most D + 1 to degree at most D. -/
@[expose] def EvalShiftDrop : Prop :=
  ∀ n D : ℕ, ∀ (f : Coeff n (D + 1)) (a : V n),
    ∃ p : Coeff n D, ∀ x, eval p x = eval f (x + a) + eval f x

end PolynomialSums
