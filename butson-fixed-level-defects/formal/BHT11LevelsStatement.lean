module

public import BHT11AmplifyStatement
public import BHC5CurveRows
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient

public section

noncomputable section
namespace BHT11Levels
open BHT11Amplify
export Butson.SheetMeasure.CurveRows (attainable)

/-- Universal equality of full real and rational defects for the chosen root alphabet. -/
@[expose] def equalAt (q : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (H : Matrix I I ℂ),
    (∀ i j, H i j ^ q = 1) → hadamard H →
    full Complex.ofRealHom H = rational H

/-- The five candidate alphabet sizes for universal equality. -/
@[expose] def exceptional (q : ℕ) : Prop :=
  q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6

/-- Two level residues followed by a word over a prime divisor of the level. -/
abbrev Axis (q p r : ℕ) := (ZMod q × ZMod q) × (Fin r → ZMod p)

/-- Exact-level family with the seed lower bound and eventual gap comparable to squared order. -/
@[expose] def witness (q p C R : ℕ) [NeZero q] [pn : NeZero p]
    (X : ∀ r : ℕ, Matrix (Axis q p r) (Axis q p r) ℂ) : Prop :=
  Nat.totient q * (Nat.totient q - 3) ≤ gap (X 0) ∧
  ∀ r : ℕ,
    Fintype.card (Axis q p r) = q^2 * p^r ∧
    (∀ i j, X r i j ^ q = 1) ∧ hadamard (X r) ∧
    IsLeast (attainable (X r)) q ∧
    (R ≤ r → (q^2 * p^r)^2 ≤ C * gap (X r) ∧
      gap (X r) ≤ C * (q^2 * p^r)^2)

/-- Theorem 11 gives the equality classification and quadratic gaps at nonexceptional levels. -/
@[expose] def earlier (q : ℕ) [NeZero q] : Prop :=
  (equalAt q ↔ exceptional q) ∧
  (¬ exceptional q →
    ∃ C R : ℕ, 0 < C ∧ ∀ (p : ℕ) (pp : p.Prime), p ∣ q →
      ∃ X : ∀ r : ℕ, Matrix (Axis q p r) (Axis q p r) ℂ,
        witness (pn := ⟨pp.ne_zero⟩) q p C R X)

end BHT11Levels
