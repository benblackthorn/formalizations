module

public import Cyc22SquareTideVacancy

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
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem rowOne_preimage {l : Bool} {X Y : Finset Key} (k : Slice l X Y 1) :
    ∃ (a : Key) (Z : Finset Key),Z.card=2 ∧ rowOne l a Z=bed l X Y := by
  obtain ⟨x,y,_,_⟩ := k
  obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp y
  obtain ⟨U,m⟩ := back_image (slide a) X
  have t : U.card=X.card := by rw [←moved_card (slide a) U,m]
  have xu : U.card + 1 = 10 := by rw [t]; exact x
  have u9 : U.card = 9 :=
    Nat.add_right_cancel (show U.card + 1 = 9 + 1 from xu)
  have h : (Uᶜ).card = 2 := by
    rw [Finset.card_compl,show Fintype.card Key = 11 by decide,u9]
  exact ⟨a,Uᶜ,h,by rw [rowOne,compl_compl,m,slide_zero]⟩

theorem singleton_preimage {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {s : ℕ} {p : Cell} (r : p∈slab q 1 s) :
    ∃ (l : Bool) (a : Key) (f : Bool) (h : Key) (Z N : Finset Key), Z.card=2 ∧
      0∉Z ∧ N.card=s ∧ 0∉N ∧
      (s=5 → f=false) ∧ duet Z N ∧ (rowOne l a Z,colOne f h N)=p := by
  obtain ⟨_,t,w⟩ := slab_sizes r
  obtain ⟨l,f,X,Y,M,N,x,y,v,rfl⟩ := actual_preimage r
  obtain ⟨a,Z,z,j⟩ := rowOne_preimage x
  obtain ⟨h,B,c,u,k⟩ := colOne_preimage y v
  have e := y.2.2.2
  rw [←j,←k] at r
  obtain ⟨d,g⟩ := (one_sensor hq t w l f a h z c u e).mp r
  exact ⟨l,a,f,h,Z,B,z,d,c,u,e,g,by rw [j,k]⟩

end Tide
end Regular
end Grading
end Cyc22.Rect
