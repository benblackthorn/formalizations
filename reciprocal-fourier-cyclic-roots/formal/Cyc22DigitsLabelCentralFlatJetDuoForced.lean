module

public import Cyc22DigitsLabelCentralFlatJetDuoCubicCell

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- Constant, linear, and quadratic terms of the two
quadratic portions. The first linear term is zero. -/
abbrev a0 (Q : F) := 2*Q
/-- Quadratic coefficient of the first portion, negative three times its scale. -/
abbrev a2 (Q : F) := -3*Q
/-- Constant coefficient of the second portion in the displacement parameters. -/
abbrev b0 (Z r p : F) := Z*(-3*r^2-2*p)
/-- Linear coefficient of the second portion proportional to the separation. -/
abbrev b1 (Z r : F) := -8*Z*r
open C22Incidence.CentralFold.TripleJets.DuoPlate (a2)

/-- Quadratic coefficient of the second portion, negative three times its scale. -/
abbrev b2 := @a2

/-- Constant coefficient after applying the hinge form to the two portions. -/
abbrev l0 (Q Z r p : F) := hinge (a0 Q) (b0 Z r p)
/-- Linear coefficient after applying the hinge form to the two portions. -/
abbrev l1 (Q Z r p : F) := (12*b0 Z r p+15*a0 Q)*b1 Z r
/-- Quadratic coefficient after applying the hinge form to the two portions. -/
abbrev l2 (Q Z r p : F) :=
  12*(a0 Q*a2 Q+b0 Z r p*b2 Z)+6*(b1 Z r)^2+15*(a0 Q*b2 Z+b0 Z r p*a2 Q)
/-- Cubic coefficient after applying the hinge form to the two portions. -/
abbrev l3 (Q Z r : F) := (12*b2 Z+15*a2 Q)*b1 Z r
/-- Quartic coefficient after applying the hinge form to the two portions. -/
abbrev l4 (Q Z : F) := hinge (a2 Q) (b2 Z)

/-- Ratio determining the first forced slope parameter. -/
abbrev forceB (Q Z r : F) := fastRatio (-8*Z*r) (3*(Q+Z))
/-- Ratio determining the next slope parameter from the first. -/
abbrev forceC (U V r p beta : F) :=
  fastRatio (2*U+V*(-4*r^2+2*p-4*r*beta)) (V-U)
/-- Ratio using the hinge coefficients to determine the last slope parameter. -/
abbrev forceD (Q Z r p beta gamma : F) :=
  fastRatio (-(l1 Q Z r p+l2 Q Z r p*beta+l3 Q Z r*gamma)) (l4 Q Z)

/-- Slope triple computed successively from the forced ratios. -/
abbrev forceRow (Q Z U V r p : F) : Slope :=
  let b := forceB Q Z r
  let c := forceC U V r p b
  ⟨b,c,forceD Q Z r p b c⟩

/-- Slope triple specialized to a pair of model rows. -/
abbrev rise (z : Fin 4) (h k : F) : Slope :=
  forceRow (sqr (firstRow z)) (sqr (lastRow z))
    (cub (firstRow z)) (cub (lastRow z)) (h+k) (h*k)

theorem divisors (z : Fin 4) :
    3*(sqr (firstRow z)+sqr (lastRow z)) ≠ 0 ∧
    cub (lastRow z)-cub (firstRow z) ≠ 0 ∧
    l4 (sqr (firstRow z)) (sqr (lastRow z)) ≠ 0 := by
  fin_cases z <;> decide

/-- Opposite marks and opposite holes would make the
weighted Hankel determinant zero, regardless of product. -/
theorem zero_sum_holes {z : Fin 4} (hs : h+k = 0) : (rise z h k).det = 0 := by
  simp [Slope.det,forceD,forceB,fastRatio,l1,l3,b1,hs]

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
