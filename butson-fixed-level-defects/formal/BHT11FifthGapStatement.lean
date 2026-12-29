module

public import BHT11AmplifyStatement
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import BHFifthRoot

public section

noncomputable section
namespace BHT11FifthGap
open BHT11Amplify
open scoped ComplexConjugate

/-- Two residues modulo five indexing one site of the order-25 seed. -/
abbrev Base := ZMod 5 × ZMod 5
/-- A seed site with an additional length-`r` word of quintic Fourier indices. -/
abbrev Axis (r : ℕ) := Base × (Fin r → ZMod 5)

/-- Chosen primitive fifth root for all factors in the exact gap formula. -/
@[expose] def root : ℂ := BHP3Rect.Numbered.fifthRoot

/-- Tensor the order-25 matrix with a Fourier matrix on each added word coordinate. -/
@[expose] def board (H : Matrix Base Base ℂ) (r : ℕ) : Matrix (Axis r) (Axis r) ℂ :=
  Matrix.of fun i j =>
    H i.1 j.1 * ∏ t : Fin r, root ^ (i.2 t * j.2 t).val

/-- Dimension of the seed tangent span with the zero pair as both marked indices. -/
@[expose] def marked {F : Type} [Field F] (σ : F →+* ℂ) (H : Matrix Base Base ℂ) : ℕ :=
  Module.finrank F ↥(Submodule.span F {X : Matrix Base Base F |
    (∀ i k, i ≠ k →
      (∑ j, H i j * conj (H k j) * (σ (X i j) - σ (X k j))) = 0) ∧
    (∀ i, X i (0,0) = 0) ∧ ∀ j, X (0,0) j = 0})

/-- Existence of a quintic seed with dephased defects 64 and 40 and product gap density `24/625`. -/
@[expose] def printed : Prop :=
  ∃ H : Matrix Base Base ℂ,
    Fintype.card Base = 25 ∧ (∀ i j, H i j ^ 5 = 1) ∧ hadamard H ∧
    (marked Complex.ofRealHom H, marked (Rat.castHom ℂ) H) = (64,40) ∧
    ∀ r : ℕ, 625 * full Complex.ofRealHom (board H r) =
      625 * full (Rat.castHom ℂ) (board H r) + 24 * Fintype.card (Axis r)^2

end BHT11FifthGap
