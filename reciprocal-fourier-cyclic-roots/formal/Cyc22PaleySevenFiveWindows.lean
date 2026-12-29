module

public import Cyc22PaleySevenFiveLaw

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

variable {K : Type} [Mul K] [Add K] [Sub K] [Neg K]

/-- First signed block of six samples in the fifth-order recurrence. -/
abbrev firstBlock (p : FiveFilter K) (w : F → K) :=
  recur5 p (w 2) (-w 3) (-w 4) (w 5) (-w 6) (w 7)
/-- Second signed block of six samples shifted by one position. -/
abbrev secondBlock (p : FiveFilter K) (w : F → K) :=
  recur5 p (-w 3) (-w 4) (w 5) (-w 6) (w 7) (w 8)
/-- Wave evaluated at the negated residue. -/
abbrev opposite (w : F → K) := fun t => w (-t)

/-- Alternating product of the two recurrence blocks and their reversals. -/
abbrev freeTest (p : FiveFilter K) (w : F → K) :=
  firstBlock p w * secondBlock p (opposite w) - firstBlock p (opposite w) * secondBlock p w

/-- Odd part of the wave relative to the chosen shift. -/
abbrev skew (w : F → K) (h t : F) := w (t-h) - w (-(t-h))

variable [Zero K]

/-- Recurrence block beginning three steps before the center. -/
abbrev west (p : FiveFilter K) (w : F → K) (h : F) :=
  recur5 p (skew w h (-3)) (-skew w h (-2)) (-skew w h (-1))
    0 (skew w h 1) (skew w h 2)

/-- Recurrence block beginning two steps before the center. -/
abbrev innerBlock (p : FiveFilter K) (w : F → K) (h : F) :=
  recur5 p (-skew w h (-2)) (-skew w h (-1)) 0
    (skew w h 1) (skew w h 2) (-skew w h 3)

/-- Recurrence block beginning one step before the center. -/
abbrev outerBlock (p : FiveFilter K) (w : F → K) (h : F) :=
  recur5 p (-skew w h (-1)) 0 (skew w h 1)
    (skew w h 2) (-skew w h 3) 0

/-- Recurrence block beginning at the center. -/
abbrev east (p : FiveFilter K) (w : F → K) (h : F) :=
  recur5 p 0 (skew w h 1) (skew w h 2) (-skew w h 3) 0 0

/-- Weighted sum of shifted blocks with the common recurrence coefficients. -/
abbrev commonBlock (p : FiveFilter K) (w : F → K) (h : F) :=
  p.n3 * west p w h + p.n2 * innerBlock p w h

/-- Closing combination of recurrence blocks at residue four. -/
abbrev closeFour (p : FiveFilter K) (w : F → K) :=
  p.n3 * outerBlock p w 4 + p.n4 * innerBlock p w 4

/-- Closing combination of recurrence blocks at residue five. -/
abbrev closeFive (p : FiveFilter K) (w : F → K) :=
  p.n3 * (p.n1 * outerBlock p w 5 + p.n0 * east p w 5) +
    (p.n1 * p.n4 - p.n0 * p.n5) * innerBlock p w 5

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
