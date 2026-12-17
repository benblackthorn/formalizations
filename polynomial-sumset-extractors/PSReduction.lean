module

public import PolynomialSums

/-! Affine prescriptions for observations of binary polynomials on a flat. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- On a flat of dimension `a`, the `a` observed bits agree with an affine map
at a minimum of `2 ^ k` points. The projection `π` identifies the flat with `V a`.
Adding the pullback of `P` changes the observation at `x` by `grad P (π x)`.
The observation can include an arbitrary fixed offset at each input. -/
@[expose] def FlatHits {n D a : ℕ} (k : ℕ) (T : Coeff n D → V n → V a)
    (f : Coeff n D) : Prop :=
  ∃ (x₀ : V n) (X : V a →ₗ[F] V n),
    (∃ π : V n →ₗ[F] V a, Function.Bijective (fun t => π (X t)) ∧
      ∀ (P : Coeff a D) (p : Coeff n D), (∀ x, eval p x = eval P (π x)) →
        ∀ (f₀ : Coeff n D) (x : V n), T (f₀ + p) x = T f₀ x + grad P (π x)) ∧
    ∃ (L : V a →ₗ[F] V a) (c : V a),
      2 ^ k ≤ Nat.card {t : V a // T f (x₀ + X t) = L t + c}

/-- The prescribed-gradient bound gives a simultaneous tail bound for any fixed
family of at most `2 ^ (m * a * n)` observations per dimension `k ≤ a ≤ n`.
The constant is uniform in the family. The flat and the affine prescription
can depend on the sampled polynomial. -/
@[expose] def GradientTransfer (d : ℕ) : Prop :=
  GradientTail d → ∀ m : ℕ, ∃ C : ℕ, 0 < C ∧
    ∀ n k b : ℕ, 1 ≤ k → k ≤ n → C * n ≤ k ^ d → C * b ≤ k ^ (d + 1) →
    ∀ (ι : ℕ → Type) [∀ a, Fintype (ι a)]
      (T : ∀ a, ι a → Coeff n (d + 1) → V n → V a),
      (∀ a, k ≤ a → a ≤ n → Fintype.card (ι a) ≤ 2 ^ (m * a * n)) →
      ∀ E : Coeff n (d + 1) → Prop,
        (∀ f, E f → ∃ a, k ≤ a ∧ a ≤ n ∧ ∃ i : ι a, FlatHits k (T a i) f) →
        Rare E b

end PolynomialSums
