module

public import Cyc22SquareTideOriginalMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Recovery
open Cyc22.Eleven
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem ten_loss (A : Matrix (Fin 10) (Fin 10) ℂ) :
    A.rank<10 ↔ A.det=0 := by
  constructor
  · intro h
    by_contra d
    rw [Matrix.rank_of_det_ne_zero d,Fintype.card_fin] at h
    exact (Nat.lt_irrefl 10) h
  · intro d
    by_contra ge
    have a := Matrix.rank_le_card_width A
    rw [Fintype.card_fin] at a
    have f : Function.Surjective A.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by
        rw [Fintype.card_fin]
        exact le_antisymm a (Nat.le_of_not_gt ge))
    have k : IsUnit A.det := A.isUnit_iff_isUnit_det.mp
      (Matrix.mulVec_surjective_iff_isUnit.mp f)
    exact k.ne_zero d

/-- Test the signed ten by ten matrix of the two shores at both sets of evaluation points. -/
@[expose] def testTen (U V : Shore) : Bool := darkness (ticketMatrix U V)

theorem original_test {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} (u : U.card=10) (v : V.card=10) :
    testTen U V=true ↔ (block q U V).rank<10 := by
  rw [testTen,darkness_iff hq,←ten_loss,physical_sample hq u v]

end Recovery
end Tide
end Regular
end Grading
end Cyc22.Rect
