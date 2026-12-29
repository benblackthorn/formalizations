module

public import BHP8ScaleConstants
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Defs

public section

/- Numerical clauses of the prime inversion theorem.
   The two comparisons with other named examples are separate. -/
noncomputable section
namespace BHT10Inversion
open scoped ComplexConjugate

/-- One of two blocks together with a residue indexing a site inside it. -/
abbrev Axis (p : ℕ) := Bool × ZMod p

/-- Standard positive primitive root of order `p`. -/
noncomputable abbrev root (p : ℕ) : ℂ := BHPrintedPair.P8.positive p

/-- Fourier character evaluated at the indicated residue. -/
@[expose] def tone {p : ℕ} (x : ZMod p) : ℂ := root p ^ x.val

/-- Two Fourier blocks above and inverse-column Fourier blocks below, with lower right negated. -/
@[expose] def seed (p : ℕ) : Matrix (Axis p) (Axis p) ℂ := Matrix.of fun i c =>
  if i.1 then
    if c.1 then -tone (i.2 * c.2⁻¹) else tone (i.2 * c.2⁻¹)
  else tone (i.2 * c.2)

-- The range starts at zero; its first term for positive m is gcd(0,m) = m.
/-- Sum of the gcds with `m` over one full set of residues, including zero. -/
@[expose] def gamma (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, Nat.gcd i m

variable {I K : Type} [Fintype I] [Field K]

/-- Full row-orthogonality equations with velocities embedded by the chosen field map. -/
@[expose] def equations (σ : K →+* ℂ) (H : Matrix I I ℂ) : Set (Matrix I I K) :=
  BHPrintedPair.P8.rows σ H

/-- Dimension over the coefficient field of the span of the full tangent solutions. -/
@[expose] def full (σ : K →+* ℂ) (H : Matrix I I ℂ) : ℕ :=
  Module.finrank K ↥(Submodule.span K (equations σ H))

/-- Dimension of the tangent span with the marked row and column set to zero. -/
@[expose] def marked (σ : K →+* ℂ) (H : Matrix I I ℂ) (a : I) : ℕ :=
  Module.finrank K ↥(Submodule.span K {X : Matrix I I K |
    X ∈ equations σ H ∧ (∀ i, X i a = 0) ∧ ∀ j, X a j = 0})

/-- Theorem 10 gives the prime inversion defect counts and the lower gap bound `2p−5`. -/
@[expose] def numerical : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let H := seed p
    Fintype.card (Axis p) = 2*p ∧
    (∀ i c, H i c * conj (H i c) = 1) ∧
    (∀ i c, (H i c)^(2*p) = 1) ∧
    (∀ i k, (∑ c, H i c * conj (H k c)) =
      if i = k then ((2*p : ℕ) : ℂ) else 0) ∧
    full Complex.ofRealHom H = (9*p-3)/2 + gamma (p-1) ∧
    full (Rat.castHom ℂ) H = 5*p-1 ∧
    full (Rat.castHom ℂ) H + (2*p-5) ≤ full Complex.ofRealHom H ∧
    (p = 5 → (marked Complex.ofRealHom H (false,0),
      marked (Rat.castHom ℂ) H (false,0)) = (10,5))

end BHT10Inversion
