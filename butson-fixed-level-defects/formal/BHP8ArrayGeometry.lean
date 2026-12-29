module

public import BHP8ScaleConstants
public import BHOcticDigits

public section

/-! The same ordered eighth-root array and single-clock powers for Proposition 8. -/
noncomputable section

namespace BHPrintedPair.P8
open Filter
open scoped Real Topology ComplexConjugate

/-- A labelled order-six array in its entrywise product space. -/
abbrev Seed := Fin 6 → Fin 6 → ℂ

/-- A word of six-valued indices for an ordinary tensor power. -/
abbrev Word (r : ℕ) := Fin r → Fin 6
/-- A tensor word with one extra Fourier coordinate. -/
abbrev WithClock (q r : ℕ) := Word r × ZMod q

/-- Eighth-root seed of equation (1) at the positive primitive root. -/
@[expose] def base : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i j => positive 8 ^ (table i j).val

/-- Ordinary tensor power of the order-six seed. -/
@[expose] def power (r : ℕ) : Matrix (Word r) (Word r) ℂ :=
  Matrix.of fun i j => ∏ n : Fin r, base (i n) (j n)

/-- Attach one order-`q` Fourier matrix to the entire tensor power. -/
@[expose] def attached (q r : ℕ) : Matrix (WithClock q r) (WithClock q r) ℂ :=
  Matrix.of fun x y => power r x.1 y.1 * positive q ^ (x.2*y.2).val

end BHPrintedPair.P8
end
