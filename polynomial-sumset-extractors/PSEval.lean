module

public import PolynomialSums
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! Evaluation of squarefree polynomials over the binary field. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- Precomposition with any affine map preserves the degree bound, even for zero-dimensional
spaces and constant polynomials. -/
@[expose] def EvalCompAffine : Prop :=
  ∀ {a n D : ℕ} (f : Coeff n D) (A : V a →ᵃ[F] V n),
    ∃ g : Coeff a D, ∀ x : V a, eval g x = eval f (A x)

/-- A product of at most D affine forms has degree at most D. The forms can coincide,
and the empty product represents one. -/
@[expose] def EvalProdAffine : Prop :=
  ∀ {a D : ℕ} {ι : Type} (s : Finset ι) (L : ι → V a →ᵃ[F] F), s.card ≤ D →
    ∃ g : Coeff a D, ∀ x : V a, eval g x = ∏ i ∈ s, L i x

/-- Finite linear combinations of polynomials of degree at most D have the same degree
bound. The coefficients are the corresponding linear combination of coefficient vectors. -/
@[expose] def EvalSumSmul : Prop :=
  ∀ {a D : ℕ} {ι : Type} (s : Finset ι) (c : ι → F) (f : ι → Coeff a D) (x : V a),
    eval (∑ i ∈ s, c i • f i) x = ∑ i ∈ s, c i * eval (f i) x

/-- For every coordinate, the difference under its unit shift equals the formal partial
derivative of the squarefree polynomial. -/
@[expose] def GradEqSumTangent : Prop :=
  ∀ {n D : ℕ} (f : Coeff n D) (x : V n) (i : Fin n),
    grad f x i = ∑ s, f s * tangent D x (Pi.single i 1) s

/-- Values on the binary cube determine every squarefree coefficient, even when D exceeds n. -/
@[expose] def EvalInjective : Prop :=
  ∀ {n D : ℕ}, Function.Injective (eval (n := n) (D := D))

end PolynomialSums
