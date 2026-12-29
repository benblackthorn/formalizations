module

public import Cyc22SquareKeelLowCraft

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

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

theorem front_inverse {x y : Crew} {Z K : FiveSlots}
    (u : rising Z) (v : rising K) (e : front65 x Z=front65 y K) :
    x=y ∧ Z.keys=K.keys := by
  have ord (d : Crew) (A : FiveSlots) (a : rising A) :
      (travel (CrewKey d) (row3 (Harbor.anchor (rowMode d)))).card <
        (travel (CrewKey d) A.keysᶜ).card := by
    have s := (five_keys a).1
    rw [moved_card,moved_card,row_size (Harbor.every_anchor _),
      Finset.card_compl,show Fintype.card Key=11 by decide,s]
    decide
  obtain ⟨b,k,h⟩ := bed_inverse (ord x Z u) (ord y K v) e
  rw [short_travel,short_travel] at h
  obtain ⟨t,r⟩ := Harbor.short_read h
  have dx : x=y := Prod.ext b (Prod.ext t r)
  subst y
  have a := congrArg (fun S : Finset Key => Sᶜ) (travel_cancel _ k)
  exact ⟨rfl,by simpa using a⟩

theorem front_preimage {L : Shore} {l : Bool} {X Y : Finset Key}
    (p : presents L l X Y) (a : X.card=6) (b : Y.card=3) :
    ∃ (x : Crew) (Z : FiveSlots),rising Z ∧ front65 x Z=L := by
  let m := Harbor.total Y/3
  have s : Harbor.total Y=(Y.card:Key)*m := by
    rw [b,show ((3:ℕ):Key)=3 by decide,mul_comm]
    exact (div_eq_iff (by decide : (3:Key)≠0)).mp rfl
  obtain ⟨j,h⟩ := Harbor.short_address b s
  let x : Crew := (l,m,j)
  obtain ⟨U,w⟩ := back_image (CrewKey x) X
  have c : U.card=6 := by rw [←moved_card (CrewKey x) U,w,a]
  have vacancy : (Uᶜ).card=5 := by
    rw [Finset.card_compl,show Fintype.card Key=11 by decide,c]
  obtain ⟨Z,z,k⟩ := sort_five Uᶜ vacancy
  refine ⟨x,Z,z,?_⟩
  rw [front65,short_travel,←k,compl_compl,w]
  change bed l X (Harbor.shortSheet m j)=L
  rw [←h]
  exact read_bed p

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
