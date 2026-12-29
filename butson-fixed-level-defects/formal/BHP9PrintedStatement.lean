module

public import BHP9PrintedArray
public import BHT1TensorStatement
public import BHP8ScaleConstants

public section

/- The level-twelve seed in Proposition 9 uses ordered ordinary powers. -/
noncomputable section
namespace BHP9.Printed

open Filter
open scoped Real Topology
open BHT1TensorStatement (full primed)

/-- Order of the ordinary tensor power of the six-row seed. -/
@[expose] def N (r : ℕ) : ℕ := 6^r

export BHPrintedPair.P8 (positive)

/-- Twelfth-root seed tensored with the order-`q` Fourier matrix. -/
@[expose] def K (q : ℕ) : Matrix (Site × ZMod q) (Site × ZMod q) ℂ :=
  Matrix.of fun i j => H i.1 j.1 * positive q ^ (i.2 * j.2).val

/-- The full and dephased rational shares are eventually at most a constant times `r⁻⁷`. -/
@[expose] def decay {I : Type} [Fintype I]
    (A : Matrix I I ℂ) (a : ∀ r : ℕ, Fin r → I) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
    0 < r ∧ 0 < full Complex.ofRealHom A r ∧ 0 < primed Complex.ofRealHom A a r ∧
    full (Rat.castHom ℂ) A r / full Complex.ofRealHom A r ≤ C / (r : ℝ)^7 ∧
    primed (Rat.castHom ℂ) A a r / primed Complex.ofRealHom A a r ≤ C / (r : ℝ)^7

end BHP9.Printed
end
