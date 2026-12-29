module

public import BHT11AmplifyStatement
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Butson.PrimeProduct
open BHT11Amplify
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The block matrix with one arbitrary permutation per outer row. -/
@[expose] def base (ζ : ℂ) (π : ZMod p → Equiv.Perm (ZMod p)) :
    Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ :=
  Matrix.of fun i j => ζ ^ (i.1 * j.1 + i.2 * π i.1 j.2).val

/-- The seed tensored with r copies of the Fourier matrix of order p. -/
@[expose] def product (ζ : ℂ) (π : ZMod p → Equiv.Perm (ZMod p)) (r : ℕ) :
    Matrix ((ZMod p × ZMod p) × (Fin r → ZMod p)) ((ZMod p × ZMod p) × (Fin r → ZMod p)) ℂ :=
  Matrix.of fun i j => base ζ π i.1 j.1 * ∏ k : Fin r, ζ ^ (i.2 k * j.2 k).val

/-- Both full defect formulas, written additively to avoid truncated subtraction. -/
@[expose] def Exact : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ζ : ℂ), IsPrimitiveRoot ζ p →
  ∀ (π : ZMod p → Equiv.Perm (ZMod p)) (r : ℕ),
    let M := p ^ r
    let w := p * (p - 1)
    full Complex.ofRealHom (product ζ π r) + w * M^2 =
      full Complex.ofRealHom (base ζ π) * M^2 + w * M ∧
    full (Rat.castHom ℂ) (product ζ π r) + w * M^2 =
      full (Rat.castHom ℂ) (base ζ π) * M^2 + w * M

end
end Butson.PrimeProduct
