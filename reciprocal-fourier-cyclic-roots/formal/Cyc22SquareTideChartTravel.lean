module

public import Cyc22SquareTideChart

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

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Move both layers of a tile by the same affine map and assign their order using b. -/
@[expose] def shoreAt (b : Bool) (g : Code) (P : Tile) :=
  bed b (travel g P.2ᶜ) (travel g P.1)

theorem size_ready {P : Tile} {r : ℕ} (h : Ready r P) :
    (P.2ᶜ).card+r=10 := by
  have t := Finset.card_compl_add_card P.2
  rw [h.2.1,show Fintype.card Key=11 by decide,Nat.add_succ] at t
  exact Nat.succ.inj t

theorem bare_size {P : Tile} {r : ℕ} (h : Ready r P) : (bare P).card=10 := by
  rw [bare,bed_size,h.1,size_ready h]

theorem ready_slice {P : Tile} {r : ℕ} {b : Bool}
    (h : Ready r P) (a : r≤5) (t : r=5 → b=false) (g : Code) :
    Slice b (travel g P.2ᶜ) (travel g P.1) r := by
  unfold Slice
  rw [moved_card,moved_card]
  exact ⟨size_ready h,h.1,a,t⟩

theorem shift_source {r : ℕ} {b : Bool} {X Y : Finset Key}
    (x : Slice b X Y r) (u : 0<r) :
    ∃ (a : Key) (P : Tile),Ready r P ∧ shoreAt b (slide a) P=bed b X Y := by
  obtain ⟨x,y,w,_⟩ := x
  let a : Key := center Y / (r:Key)
  obtain ⟨U,m⟩ := back_image (slide a) X
  obtain ⟨V,n⟩ := back_image (slide a) Y
  have v : V.card=r := by rw [←moved_card (slide a) V,n,y]
  have t : U.card=X.card := by rw [←moved_card (slide a) U,m]
  have k := center_shift a V
  rw [n,v,show (r:Key)*a=center Y by
    rw [mul_comm]; exact div_mul_cancel₀ _ (cast_nonzero u w)] at k
  have e : center V=0 := by
    exact add_right_cancel (show center V + center Y = 0 + center Y by rw [zero_add,←k])
  have total : U.card+(Uᶜ).card=U.card+(r+1) := calc
    _ = 11 := (Finset.card_add_card_compl U).trans (by decide : Fintype.card Key=11)
    _ = (U.card+r)+1 := by rw [t,x]
    _ = _ := Nat.add_assoc _ _ _
  refine ⟨a,(V,Uᶜ),⟨v,Nat.add_left_cancel total,e⟩,?_⟩
  change bed b (travel (slide a) (Uᶜ)ᶜ) (travel (slide a) V)=_
  rw [compl_compl,m,n]

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
