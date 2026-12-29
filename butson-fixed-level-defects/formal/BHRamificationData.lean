module

public import BHWholeGermStatement
public import Mathlib.Data.Fin.VecNotation

/-! Reconstruction data on the phase torus. Sharp on a seed expression replaces
each phase by its reciprocal, hence evaluates to ordinary conjugation here.
The same formulas with conjugation define real analytic extensions off the torus
where the displayed denominators do not vanish. -/

public section

noncomputable section

namespace BHRamification

open BHPrintedPair.P8 (positive)
open scoped ComplexConjugate

/-- Four interior entries of the framed corner in row order. -/
abbrev Quad := Fin 4 → ℂ

/-- Three labelled roots on one side of the corner. -/
abbrev Triple := Fin 3 → ℂ

/-- Interior entries at the opening matrix. -/
@[expose] def z0 : Quad := ![positive 8 ^ 3,-Complex.I,Complex.I,-1]

/-- Horizontal labels in the order of the framed columns. -/
@[expose] def x0 : Triple := ![Complex.I,-1,positive 8 ^ 7]

/-- Vertical labels in the order of the framed rows. -/
@[expose] def p0 : Triple := ![-1,-Complex.I,positive 8 ^ 7]

/-- The horizontal product at the double root. -/
@[expose] def w0 : ℂ := -positive 8

/-- Transposition interchanges the two sides. -/
@[expose] def tr (z : Quad) : Quad := ![z 0,z 2,z 1,z 3]

/-- First sum in (S.2.8). -/
@[expose] def s (z : Quad) : ℂ := -(1 + z 0 + z 1)

/-- Second sum in (S.2.8). -/
@[expose] def t (z : Quad) : ℂ := -(1 + z 2 + z 3)

/-- Sum of quotients in (S.2.8). -/
@[expose] def r (z : Quad) : ℂ := -(1 + z 2 / z 0 + z 3 / z 1)

/-- Companion determinant in (S.2.41). -/
@[expose] def delta (z : Quad) : ℂ := r z * conj (r z) - t z * conj (t z)

/-- Linear coefficient in (S.2.18). -/
@[expose] def a1 (z : Quad) : ℂ := 2 * delta z * s z

/-- Quadratic coefficient in (S.2.18). -/
@[expose] def a2 (z : Quad) : ℂ := -delta z * (s z * conj (s z) + 3)

/-- Cubic coefficient in (S.2.18). -/
@[expose] def a3 (z : Quad) : ℂ := 2 * delta z * conj (s z)

/-- Constant coefficient in (S.2.19). -/
@[expose] def b0 (z : Quad) : ℂ :=
  let S := s z
  let T := t z
  let R := r z
  (-(conj R)^2) * T + conj R * S * T * conj T - 3 * conj R * S - S^2 * conj T

/-- Linear coefficient in (S.2.19). -/
@[expose] def b1 (z : Quad) : ℂ :=
  let S := s z
  let T := t z
  let R := r z
  R * (conj R)^2 - R * conj R * S * conj T + (conj R)^2 * conj S * T -
    conj R * S * conj S * T * conj T + 3 * conj R * S * conj S -
    conj R * T * conj T + S^2 * conj S * conj T + S * T * (conj T)^2

/-- Quadratic coefficient in (S.2.19). -/
@[expose] def b2 (z : Quad) : ℂ :=
  let S := s z
  let T := t z
  let R := r z
  (-R) * (conj R)^2 * conj S + R * conj R * S * conj S * conj T +
    R * conj R * conj T - R * S * (conj T)^2 - conj R * S * (conj S)^2 +
    conj R * conj S * T * conj T - 3 * S * conj S * conj T - T * (conj T)^2

/-- Cubic coefficient in (S.2.19). -/
@[expose] def b3 (z : Quad) : ℂ :=
  let S := s z
  let T := t z
  let R := r z
  (-R) * conj R * conj S * conj T + R * (conj T)^2 + conj R * (conj S)^2 +
    3 * conj S * conj T

/-- Uncancelled numerator A. -/
@[expose] def num (z : Quad) (x : ℂ) : ℂ := a1 z * x + a2 z * x^2 + a3 z * x^3

/-- Uncancelled denominator B. -/
@[expose] def den (z : Quad) (x : ℂ) : ℂ :=
  b0 z + b1 z * x + b2 z * x^2 + b3 z * x^3

/-- The companion to the chosen coordinate in (S.2.36). -/
@[expose] def mate (z : Quad) (x : ℂ) : ℂ := -num z x / den z x

/-- Leading coefficient of the reciprocal sextic (S.2.20). -/
@[expose] def c6 (z : Quad) : ℂ := -b3 z * conj (b0 z)

/-- Middle coefficient of the reciprocal sextic (S.2.20). -/
@[expose] def c3 (z : Quad) : ℂ :=
  a1 z * conj (a1 z) + a2 z * conj (a2 z) + a3 z * conj (a3 z) -
    (b0 z * conj (b0 z) + b1 z * conj (b1 z) +
      b2 z * conj (b2 z) + b3 z * conj (b3 z))

/-- Sum of the roots in (S.2.25). -/
@[expose] def U (z : Quad) : ℂ := -c3 z / ((1 + s z * conj (s z)) * c6 z)

/-- Product of the roots in (S.2.25). -/
@[expose] def V (z : Quad) : ℂ := conj (c6 z) / c6 z

/-- Normalized discriminant. -/
@[expose] def omega (z : Quad) : ℂ := U z ^ 2 / V z - 4

/-- Vertical product under the affine minus matching (S.2.42). -/
@[expose] def vertical (z : Quad) (u : ℂ) : ℂ :=
  (U (tr z) - delta (tr z) * c6 z / (delta z * c6 (tr z)) * (2 * u - U z)) / 2

/-- Coordinate cubic in (S.2.16). -/
@[expose] def cubic (z : Quad) (u x : ℂ) : ℂ :=
  x^3 - s z * x^2 + u * conj (s z) * x - u

end BHRamification
end
