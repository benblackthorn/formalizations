module

public import Cyc22PaleyEightNoSpareTwoProbes

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic renaming H → cut3

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace TwoCut

open FiveCut FourCut

open ThreeCut (bAt cAt dAt)

variable {X Y : Keys} {x y : Quartet}

/-- Conserve the row quartets, not the frequency chart, when using
the original degree comparison. -/
theorem row_equations
    (ix : positions x = X) (iy : positions y = Y)
    (mx : mass (slots x) = 0) (my : mass (slots y) = 0) (e : qX x = qX y)
    {m : CentralFold.TripleJets.Labels} (i : center3 m = 0) (j : Sites m = missing X Y)
    (z : F) :
    cut3 (middle m) (base m) z *
      (cut4 0 (bAt x) (cAt x) (dAt x) z * cut4 0 (bAt x) (cAt y) (dAt y) z) = 0 := by
  have eq : bAt x = bAt y := by
    unfold qX at e
    rw [bAt,bAt,alpha,alpha,e]
  have l := ThreeCut.row_factor mx
  have r := ThreeCut.row_factor my
  rw [ix] at l
  rw [iy,← eq] at r
  by_cases u : z ∈ X ∪ Y
  · rcases Finset.mem_union.mp u with g | g
    · rw [(l z).mp g,zero_mul,mul_zero]
    rw [(r z).mp g,mul_zero,mul_zero]
  have p : z ∈ Sites m := by rw [j]; exact Finset.mem_compl.mpr u
  rw [(cubic_exact i z).mp p,zero_mul]

/-- Centered quartets with equal nonzero quadratic moments and different cubic moments. -/
structure Aligned (x y : Quartet) : Prop where
  x0 : mean (slots x) = 0
  y0 : mean (slots y) = 0
  same : qX x = qX y
  unit : qX x ≠ 0
  different : uX x ≠ uX y

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
