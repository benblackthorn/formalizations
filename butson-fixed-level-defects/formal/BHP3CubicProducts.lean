module

public import Mathlib.Algebra.Ring.Defs

import Mathlib.Tactic.Ring

/- Cubics for Proposition 3 and Theorem 4.
   The polynomials generic2 and special2 are twice det(xI - B₁)
   on a moving three-space. They use B₁ itself. Four factors
   give the integer rows before division by 16. -/
namespace BHP3CRT.Cubic

variable {R : Type*} [CommRing R]

/-- Fifth cyclotomic polynomial evaluated at `t`. -/
@[expose] public def phi (t : R) : R := t^4 + t^3 + t^2 + t + 1

/-- Twice the characteristic polynomial of the half-scaled generic block at a fifth root. -/
@[expose] public def generic2 (t x : R) : R :=
  2*x^3 - (t + t^2)*(x^2 + x) + 2*t^3

/-- Twice the characteristic polynomial of the half-scaled special block at a fifth root. -/
@[expose] public def special2 (t x : R) : R :=
  2*x^3 - (t + t^2)*x^2 - (1 + t^4)*x + 2*t

end BHP3CRT.Cubic
