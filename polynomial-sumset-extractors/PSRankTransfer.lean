module

public import PSReduction

/-! The transfer bound when the observation dimension also has a lower bound. -/

public section
namespace PolynomialSums

/-- For observations on a flat of dimension a with r ≤ 2a, retain the extra
factor r in the error exponent. Taking r = k recovers the original transfer. -/
@[expose] def RankTransfer (d : ℕ) : Prop :=
  GradientTail d → ∀ m : ℕ, ∃ C : ℕ, 0 < C ∧
    ∀ n k r b : ℕ, 1 ≤ k → k ≤ r → r ≤ n → C * n ≤ k ^ d → C * b ≤ r * k ^ d →
    ∀ (ι : ℕ → Type) [∀ a, Fintype (ι a)]
      (T : ∀ a, ι a → Coeff n (d + 1) → V n → V a),
      (∀ a, k ≤ a → a ≤ n → Fintype.card (ι a) ≤ 2 ^ (m * a * n)) →
      ∀ E : Coeff n (d + 1) → Prop,
        (∀ f, E f → ∃ a, k ≤ a ∧ a ≤ n ∧ r ≤ 2 * a ∧ ∃ i : ι a, FlatHits k (T a i) f) →
        Rare E b

end PolynomialSums
