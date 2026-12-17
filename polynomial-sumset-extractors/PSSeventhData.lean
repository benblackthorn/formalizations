module

public import PolynomialSums
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Second differences, derivative estimates, and the affine spans of two-block maps. -/

public section
noncomputable section
namespace PolynomialSums.Seventh

variable {n : ℕ}

/-- Difference in directions `w` and `u`. -/
@[expose] def second (g : V n → F) (w u x : V n) : F :=
  g (x + u + w) + g (x + u) + g (x + w) + g x

/-- At most sixteen directions give constant second differences. In all other
directions some translation interchanges the two values. -/
@[expose] def SmallRadical (g : V n → F) : Prop :=
  ∀ w : V n, w ≠ 0 → ∃ B : Finset (V n), B.card ≤ 16 ∧
    (∀ u ∈ B, ∀ x : V n, second g w u x = second g w u 0) ∧
    ∀ u : V n, u ∉ B → ∃ v : V n, ∀ x : V n, second g w u (x + v) ≠ second g w u x

/-- The absolute Walsh sums of all affine twists of nonzero derivatives are at
most four times two to the integer part of half the dimension. -/
@[expose] def DerivativeBound (g : V n → F) : Prop :=
  ∀ w : V n, w ≠ 0 → ∀ (a : V n →ₗ[F] F) (c : F),
    (∑ x : V n, bitSign (g (x + w) + g x + a x + c)) ^ 2 ≤ ((2 : ℝ) ^ (n / 2 + 2)) ^ 2

/-- Large subsets of a map with small character sums span large affine spaces. -/
@[expose] def SpanBound (n l : ℕ) : Prop :=
  ∀ φ : V n → V (n + n),
    (∀ a : V (n + n), a ≠ 0 → (∑ x, bitSign (φ x ⬝ᵥ a)) ^ 2 ≤ ((2 : ℝ) ^ (n / 2 + 2)) ^ 2) →
    ∀ (A : Finset (V n)) (z : V (n + n)) (U : Submodule F (V (n + n))),
      2 ^ l ≤ A.card → (∀ x ∈ A, φ x - z ∈ U) → n + l ≤ Module.finrank F U

end PolynomialSums.Seventh
