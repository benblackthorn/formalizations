module

public import Cyc22SquareTideEliminationNull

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

variable {K : Type} [Field K] {n : ℕ}

/-- Prepend the coordinate a to the row w. -/
@[expose] def raiseRow (a : K) (w : Fin n → K) (j : Fin (n+1)) : K :=
  Fin.cases a w j

omit [Field K] in
theorem raise_zero (a : K) (w : Fin n → K) : raiseRow a w 0=a := rfl

omit [Field K] in
theorem raise_succ (a : K) (w : Fin n → K) (j : Fin n) :
    raiseRow a w j.succ=w j := rfl

theorem row_splice (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (u : Fin (n+1) → K) (i : Fin (n+1)) :
    A.mulVec u i=A i 0*u 0+∑ j : Fin n,A i j.succ * u j.succ :=
  Fin.sum_univ_succ (fun j : Fin (n+1) => A i j*u j)

theorem shrink_splice (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (u : Fin (n+1) → K) (i : Fin n) :
    (shrink A).mulVec (fun j => u j.succ) i =
      A 0 0*A.mulVec u i.succ-A i.succ 0*A.mulVec u 0 := by
  change (∑ j : Fin n,(A 0 0*A i.succ j.succ-A i.succ 0*A 0 j.succ)*u j.succ) = _
  rw [row_splice A u i.succ,row_splice A u 0]
  simp only [sub_mul,mul_add,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  ring

theorem shrink_out (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (p : A 0 0≠0) (h : dead A) : dead (shrink A) := by
  obtain ⟨u,z,t⟩ := h
  refine ⟨fun j => u j.succ,?_,?_⟩
  · intro e
    have tail (i : Fin n) : u i.succ=0 := congrFun e i
    have r := congrFun t 0
    rw [row_splice] at r
    have b : A 0 0 * u 0=0 := by simpa [tail] using r
    apply z
    funext i
    exact Fin.cases ((mul_eq_zero.mp b).resolve_left p) tail i
  · funext i
    rw [shrink_splice,t]
    simp

end Recovery
end Tide
end Regular
end Grading
end Cyc22.Rect
