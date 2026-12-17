module

public import PolynomialSums

/-! The directional bias estimate. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- The derivative on `U` has degree at most `d`. Each bad translate gives
a biased completion of this same polynomial in the coordinates `X`. -/
@[expose] def DirectionRestriction : Prop :=
  ∀ n t d : ℕ, 1 ≤ d → ∀ (f : Coeff n (d + 1)) (U : Submodule F (V n))
    (X : V t ≃ₗ[F] U) (a : V n), ∃ g : Coeff t d,
      (∀ y, eval g y = eval f ((X y).val + a) + eval f (X y).val) ∧
      ∀ b : ℕ, BadDirection b f U a → BiasedCompletion b g

/-- For a fixed list independent modulo `U`, the cost in bits adds across directions. -/
@[expose] def DirectionListTail : Prop :=
  ∀ n t d h b r : ℕ, 1 ≤ d →
    Rare (fun g : Coeff t d => BiasedCompletion b g) r →
    ∀ (U : Submodule F (V n)) (a : Fin h → V n), Module.finrank F U = t →
      LinearIndependent F (U.mkQ ∘ a) →
      Rare (fun f : Coeff n (d + 1) => ∀ i, BadDirection b f U (a i)) (h * r)

/-- The space and the block of shifts do not depend on `f`.
High bias forces an independent list from `2 ^ k` possible shifts. -/
@[expose] def DirectionBlock : Prop :=
  ∀ n t k h d b : ℕ, k + t = n → 1 ≤ h → h + (2 * b + 1) ≤ k →
    ∃ (U : Submodule F (V n)) (L : V k →ₗ[F] V n), Module.finrank F U = t ∧
      ∀ f : Coeff n (d + 1), BiasedCompletion b f → ∃ a : Fin h → V k,
        LinearIndependent F (U.mkQ ∘ L ∘ a) ∧
        ∀ i, BadDirection (2 * b + 1) f U (L (a i))

end PolynomialSums
