module

public import BHT4FourPhases
public import BHP3DiagonalActual

public section

/- Each Pack slot is a continuous circle character on the
   same four-torus. We do not identify the column type Pack with Site. -/
namespace BHT4Block.Torus

open BHP3CRT.Cubic BHP3CRT.Cubic.Quintic BHP3CRT.Cubic.Quintic.Phases
open BHP3CRT.Rotations BHP3Rect.Spectrum BHP3Rect.Spectrum.Listed

/-- Continuous character from the four-torus to the circle. -/
structure Coord where
  /-- Circle value at each choice of the four phases. -/
  val : Four → Circle
  /-- The neutral phase tuple maps to one. -/
  one : val 1 = 1
  /-- Multiplication of phase tuples multiplies the character values. -/
  mul : ∀ a b, val (a*b) = val a * val b
  /-- Continuity in all four phases together. -/
  cont : Continuous val

end BHT4Block.Torus
