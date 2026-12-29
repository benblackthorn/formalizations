module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

variable {I K : Type} [Fintype I] [Fintype K]

/-- The finite Fourier table will be bound on the original labels. No
orthogonality, distinctness, or weight restrictions enter these definitions. -/
noncomputable abbrev read (A : K → I → ℂ) (x : I → ℂ) (k : K) : ℂ :=
  ∑ i : I, A k i * x i

/-- Pointwise reciprocal of the input vector. -/
noncomputable abbrev inverse (x : I → ℂ) (i : I) : ℂ := (x i)⁻¹

/-- Products of the two transforms on a vector and its reciprocal. -/
noncomputable abbrev profile (A B : K → I → ℂ) (x : I → ℂ) (k : K) : ℂ :=
  read A x k * read B (inverse x) k

/-- The two transforms preserve the bilinear pairing up to the input dimension. -/
@[expose] def dual (A B : K → I → ℂ) : Prop :=
  ∀ x y : I → ℂ, (∑ k : K, read A x k * read B y k) =
    (Fintype.card I : ℂ) * (∑ i : I, x i * y i)

/-- Only strictly interior multiples can obstruct finiteness. -/
@[expose] def avoids (n : ℕ) (w : K → ℂ) : Prop :=
  ∀ (S : Finset K), S.Nonempty → S ≠ Finset.univ →
    ∀ r : ℕ, 0 < r → r < n → (∑ k ∈ S, w k) ≠ (n : ℂ) * (r : ℂ)

/-- Nonzero coordinates and the prescribed transform products. -/
@[expose] def torus (A B : K → I → ℂ) (w : K → ℂ) (x : I → ℂ) : Prop :=
  (∀ i : I, x i ≠ 0) ∧ ∀ k : K, profile A B x k = w k

/-- Torus solutions with coordinate one at the chosen origin. -/
@[expose] def fibre (A B : K → I → ℂ) (w : K → ℂ) (o : I) : Set (I → ℂ) :=
  {x | x o = 1 ∧ torus A B w x}

open MvPolynomial

/-- One equation for the chosen chart, both time lists, and every
frequency. The redundant radial row is retained. -/
noncomputable abbrev equations (A B : K → I → ℂ) (w : K → ℂ) (o : I) :
    Option (I ⊕ K) → MvPolynomial (I ⊕ I) ℂ
  | none => X (.inl o) - 1
  | some (.inl i) => X (.inl i) * X (.inr i) - 1
  | some (.inr k) =>
      (∑ i : I, C (A k i) * X (.inl i)) * (∑ i : I, C (B k i) * X (.inr i)) - C (w k)

/-- Coordinate algebra of the normalized reciprocal equations. -/
abbrev scheme (A B : K → I → ℂ) (w : K → ℂ) (o : I) :=
  MvPolynomial (I ⊕ I) ℂ ⧸ Ideal.span (Set.range (equations A B w o))

/-- Finite complex dimension of the algebra and finiteness of its point set. -/
@[expose] def finiteFibre (A B : K → I → ℂ) (w : K → ℂ) (o : I) : Prop :=
  Module.Finite ℂ (scheme A B w o) ∧ (fibre A B w o).Finite

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre
