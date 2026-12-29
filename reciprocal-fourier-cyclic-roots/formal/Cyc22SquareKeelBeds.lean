module

public import Cyc22SquareKeelBed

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem bed_view (b : Bool) (X Y : Finset Key) :
    high (bed b X Y)=max X.card Y.card ∧ shared (bed b X Y)=(X∩Y).card := by
  obtain ⟨u,v⟩ := layers (bed_read b X Y)
  rw [(key_stats _).1,(key_stats _).2,literal_max]
  change _ ∧ (Cover.Moment.sheet (bed b X Y) false ∩
    Cover.Moment.sheet (bed b X Y) true).card=(X∩Y).card
  cases b with
  | false =>
    change Cover.Moment.sheet (bed false X Y) true=Y at v
    rw [u,v]
    exact ⟨rfl,rfl⟩
  | true =>
    change Cover.Moment.sheet (bed true X Y) false=Y at v
    rw [u,v,max_comm,Finset.inter_comm Y X]
    exact ⟨rfl,rfl⟩

theorem bed_inverse {b e : Bool} {X Y A B : Finset Key} (x : Y.card<X.card)
    (a : B.card<A.card) (h : bed b X Y=bed e A B) : b=e ∧ X=A ∧ Y=B := by
  obtain ⟨k,t⟩ := layers (bed_read b X Y)
  obtain ⟨i,j⟩ := layers (bed_read e A B)
  rw [h] at k t
  by_cases eq : b=e
  · subst e
    exact ⟨rfl,k.symm.trans i,t.symm.trans j⟩
  · have s : b=(!e) := by cases b <;> cases e <;> simp_all
    rw [s] at k t
    rw [Bool.not_not] at t
    have u := k.symm.trans j
    have v := t.symm.trans i
    rw [u,v] at x
    omega

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
