module

public import Cyc22SquareTideElimination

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

/-- The matrix has a nonzero vector in its kernel. -/
@[expose] def dead (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ u : Fin n → K,u≠0 ∧ A.mulVec u=0

theorem dead_iff (A : Matrix (Fin n) (Fin n) K) :
    dead A ↔ A.det=0 := by
  have k : Function.Injective A.mulVec ↔ A.det≠0 := by
    rw [Matrix.mulVec_injective_iff_isUnit,A.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  constructor
  · rintro ⟨v,nz,t⟩
    by_contra h
    exact nz ((k.mpr h) (t.trans A.mulVec_zero.symm))
  · intro d
    by_contra none
    refine (k.mp ?_) d
    intro u v e
    by_contra ne
    exact none ⟨u-v,sub_ne_zero.mpr ne,by rw [Matrix.mulVec_sub,e,sub_self]⟩

theorem leading_blank (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : ∀ i,A i 0=0) : dead A := by
  let v : Fin (n+1) → K := fun j => if j=0 then 1 else 0
  refine ⟨v,?_,?_⟩
  · intro e
    have t := congrFun e 0
    simp [v] at t
  · funext i
    change (∑ j,A i j * v j)=0
    rw [Fin.sum_univ_succ]
    simp [v,h]

theorem rotate_dead (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (j : Fin (n+1)) : dead (rotate A j) ↔ dead A := by
  constructor
  · rintro ⟨v,nz,t⟩
    refine ⟨v,nz,?_⟩
    funext i
    have r := congrFun t (flipIndex j i)
    change A.mulVec v (flipIndex j (flipIndex j i))=0 at r
    rw [flip_twice] at r
    exact r
  · rintro ⟨v,nz,t⟩
    exact ⟨v,nz,funext (fun i => congrFun t (flipIndex j i))⟩

end Recovery
end Tide
end Regular
end Grading
end Cyc22.Rect
