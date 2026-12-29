module

public import Cyc22SquareTideSingletonRule

import Mathlib.Data.Fintype.Card

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport hiding Code

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem slice_ident {r : ℕ} {l f : Bool} {X Y M N : Finset Key}
    (x : Slice l X Y r) (m : Slice f M N r)
    (e : bed l X Y = bed f M N) : l=f ∧ X=M ∧ Y=N := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨a',b',_,d'⟩ := m
  by_cases t : r=5
  · have o := (d t).trans (d' t).symm
    subst f
    have u := Keel.layers (bed_read l X Y)
    have v := Keel.layers (bed_read l M N)
    rw [e] at u
    exact ⟨rfl,u.1.symm.trans v.1,u.2.symm.trans v.2⟩
  · have small : r < 5 := lt_of_le_of_ne c t
    have two : r+r < 10 := Nat.add_lt_add small small
    have left : Y.card<X.card := by
      rw [b]
      apply Nat.lt_of_add_lt_add_right (n := r)
      rw [a]
      exact two
    have right : N.card<M.card := by
      rw [b']
      apply Nat.lt_of_add_lt_add_right (n := r)
      rw [a']
      exact two
    exact bed_inverse left right e

/-- Translation by the key a. -/
@[expose] def slide (a : Key) : Code := (a,⟨1,by decide⟩)

theorem slide_zero (a : Key) : travel (slide a) {0}={a} := by
  simp [travel,slide,moveKey]

/-- Build the first shore by translating the complement of Z and the singleton at zero. -/
@[expose] def rowOne (l : Bool) (a : Key) (Z : Finset Key) : Shore :=
  bed l (travel (slide a) Zᶜ) (travel (slide a) {0})

/-- Build the second shore by translating the occupied keys and N together. -/
@[expose] def colOne (f : Bool) (h : Key) (N : Finset Key) : Shore :=
  bed f (travel (slide h) (occupied N)) (travel (slide h) N)

theorem rowOne_ok (l : Bool) (a : Key) {Z : Finset Key} (z : Z.card=2) :
    Slice l (travel (slide a) Zᶜ) (travel (slide a) {0}) 1 := by
  unfold Slice
  rw [moved_card,moved_card,Finset.card_singleton]
  have e : (Zᶜ).card+1=10 := by
    rw [Finset.card_compl,show Fintype.card Key=11 by decide,z]
  exact ⟨e,rfl,by decide,fun p => False.elim ((by decide : (1:ℕ) ≠ 5) p)⟩

theorem colOne_ok (f : Bool) (h : Key) {N : Finset Key}
    {s : ℕ} (w : s≤5) (c : N.card=s) (u : 0∉N) (e : s=5 → f=false) :
    Slice f (travel (slide h) (occupied N)) (travel (slide h) N) s := by
  have d := Finset.card_compl_add_card (insert (0:Key) N)
  rw [Finset.card_insert_of_notMem u,c,show Fintype.card Key=11 by decide,Nat.add_succ] at d
  unfold Slice occupied
  rw [moved_card,moved_card]
  exact ⟨Nat.succ.inj d,c,w,e⟩

end Tide
end Regular
end Grading
end Cyc22.Rect
