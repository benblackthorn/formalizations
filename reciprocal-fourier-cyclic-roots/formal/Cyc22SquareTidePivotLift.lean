module

public import Cyc22SquareTidePivotSplice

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

theorem shrink_in (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (p : A 0 0≠0) (h : dead (shrink A)) : dead A := by
  obtain ⟨u,z,t⟩ := h
  let s : K := ∑ j : Fin n,A 0 j.succ*u j
  let v := raiseRow (-s/A 0 0) u
  have tail (j : Fin n) : v j.succ=u j := raise_succ _ _ _
  have head : v 0 = -s/A 0 0 := raise_zero _ _
  have top : A.mulVec v 0=0 := by
    rw [row_splice]
    simp only [tail,head]
    change A 0 0*(-s/A 0 0)+s=0
    rw [mul_comm,div_mul_cancel₀ _ p,neg_add_cancel]
  refine ⟨v,?_,?_⟩
  · intro e
    apply z
    funext j
    exact (tail j).symm.trans (congrFun e j.succ)
  · funext i
    have other (j : Fin n) : A.mulVec v j.succ=0 := by
      have e := shrink_splice A v j
      have r : (fun k : Fin n => v k.succ)=u := funext tail
      rw [r,t,top] at e
      have d : A 0 0 * A.mulVec v j.succ=0 := by simpa using e.symm
      exact (mul_eq_zero.mp d).resolve_left p
    exact Fin.cases top other i

end Recovery
end Tide
end Regular
end Grading
end Cyc22.Rect
