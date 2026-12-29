module

public import Mathlib.Algebra.Field.ZMod

/-! Define the affine types used in the table of crossed actions. -/

public section

namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale

/-- Coefficients of powers two, three and four modulo affine functions. -/
abbrev Triple := (ZMod 5) × (ZMod 5) × (ZMod 5)
/-- The nine mixed coefficients with both degrees between two and four. -/
abbrev Grid := Triple × Triple × Triple

namespace Affine

/-- Transpose the coefficient grid to exchange the two polynomial variables. -/
@[expose]
def tr (b : Grid) : Grid :=
  ((b.1.1,b.2.1.1,b.2.2.1),(b.1.2.1,b.2.1.2.1,b.2.2.2.1),
   (b.1.2.2,b.2.1.2.2,b.2.2.2.2))

/-- Coefficients in ascending degrees 2,3,4 of f(t*x+z). -/
@[expose]
def shift (t z : (ZMod 5)) (v : Triple) : Triple :=
  (t^2*(v.1+3*z*v.2.1+6*z^2*v.2.2),t^3*(v.2.1+4*z*v.2.2),t^4*v.2.2)

/-- Substitute tk + z for the fibre coordinate and retain the terms of degrees two through four. -/
@[expose]
def right (t z : (ZMod 5)) (b : Grid) : Grid :=
  (shift t z b.1,shift t z b.2.1,shift t z b.2.2)

/-- Exchange the variables before substituting tk + z in the second coordinate of the new grid. -/
@[expose]
def J (t z : (ZMod 5)) (b : Grid) : Grid := right t z (tr b)

/-- The coefficient grids that the specified transformation leaves unchanged. -/
abbrev Fixed (f : Grid → Grid) := {b : Grid // b = f b}

/-- A nonzero field element giving an invertible affine scale. -/
abbrev Slope := {t : (ZMod 5) // t ≠ 0}
/-- A nonzero slope and an offset specify an affine permutation. -/
abbrev Aff := Slope × (ZMod 5)

/-- The printed affine types: identity, translation, and slopes minus one, two, three. -/
@[expose] def crossedType (c : Aff) : Fin 5 :=
  if c.1.val = 1 then (if c.2 = 0 then 0 else 1)
  else if c.1.val = 4 then 2 else if c.1.val = 2 then 3 else 4

end Affine
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
end
