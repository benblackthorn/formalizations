module

public import Cyc22SquareKeelDock

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

theorem dock_ruling {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {D : Dock} {R : Harbor.Trine} (h : Harbor.separates R) (g : D.tail.good) :
    ruling q D.tail.free (row3 R) D.N D.tail.cross
      (laneA (W q) D R) (laneB (W q) D R) (laneC (W q) D R) := by
  obtain ⟨N,i,j,t⟩ := D
  cases t with
  | clean => exact clear_ruling q h N
  | one w => exact single_ruling q h N w
  | both w t => exact double_ruling hq h N (w:=w) (t:=t) g

theorem dock_rank {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {D : Dock} {Z : FiveSlots} {R : Harbor.Trine} {M : Finset Key}
    (h : Harbor.separates R) (z : rising Z) (d : D.fits M) :
    (block q (bed false Z.keysᶜ (row3 R)) (bed false M D.N)).rank<9 ↔
      trueFive (W q) D R Z=0 := by
  obtain ⟨ij,fi,fj,g,u,v⟩ := d
  rw [rank_fold hq z (row_size h),u,v]
  exact by_ruling hq ij fi fj (five_keys z).2 (dock_ruling hq h g)

/-- Dock obtained from the initial data with one extra hole in the joint case. -/
@[expose] def firstDock (P : Profile) : Dock :=
  ⟨P.N,P.i,P.j,if P.joint then .one P.w else .clean⟩

theorem first_fits {P : Profile} (p : P.check 5) : (firstDock P).fits P.M := by
  obtain ⟨_,_,ij,u,v⟩ := p
  cases f : P.joint with
  | false =>
    have n : ¬ P.joint=true := by simp [f]
    rw [ite_eq_right n] at v
    rw [Profile.holes,ite_eq_right n] at u
    unfold Dock.fits firstDock
    simp only [ite_eq_right n,Tail.free,Tail.good,Tail.cross]
    exact ⟨ij,by simp,by simp,trivial,u,Finset.card_eq_zero.mp v⟩
  | true =>
    rw [ite_eq_left f] at v
    rw [Profile.holes,ite_eq_left f] at u
    unfold Dock.fits firstDock
    simp only [ite_eq_left f,Tail.free,Tail.good,Tail.cross]
    refine ⟨ij,by simp [Ne.symm v.2.1],by simp [Ne.symm v.2.2],trivial,?_,v.1⟩
    rw [u]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
