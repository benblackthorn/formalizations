module

public import Cyc22SquareKeelRuling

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

/-- Key set of the three positions in a trine. -/
@[expose] def row3 (R : Harbor.Trine) : Finset Key := {R.a,R.b,R.c}

/-- Function taking two given values on the first two keys and a third value elsewhere. -/
@[expose] noncomputable def loadThree (R : Harbor.Trine) (x y z : ℂ) : Key → ℂ :=
  loadTwo R.a R.b x y (fun _ => z)

theorem from_load {R : Harbor.Trine} (h : Harbor.separates R) (x y z : ℂ) :
    loadThree R x y z R.a=x ∧ loadThree R x y z R.b=y ∧
      loadThree R x y z R.c=z := by
  obtain ⟨ab,ac,bc,_⟩ := h
  simp [loadThree,loadTwo,Ne.symm ab,Ne.symm ac,Ne.symm bc]

theorem row_size {R : Harbor.Trine} (h : Harbor.separates R) : (row3 R).card=3 := by
  obtain ⟨ab,ac,bc,_⟩ := h
  simp [row3,ab,ac,bc]

theorem active3 (E : Finset Key) (R : Harbor.Trine) (d v : Key → ℂ) :
    Harbor.active E (row3 R) d v ↔
      (∃ t∈E,d t≠0) ∨ active (v R.a) (v R.b) (v R.c) := by
  simp [Harbor.active,row3,active]

theorem sum3 {R : Harbor.Trine} (h : Harbor.separates R) (u : Key → ℂ) :
    (∑ y∈row3 R,u y) = u R.a+u R.b+u R.c := by
  obtain ⟨ab,ac,bc,_⟩ := h
  unfold row3
  rw [Finset.sum_insert (by simp [ab,ac]),Finset.sum_insert (by simp [bc]),
    Finset.sum_singleton,add_assoc]

theorem three_charge (q : ℂ) {R : Harbor.Trine} (h : Harbor.separates R)
    (E N : Finset Key) (d v : Key → ℂ) (t : Key) :
    charge q E (row3 R) N d v t =
      (∑ y∈E,d y*W q (-t*y)) + line3 (burst (W q) N R.a)
        (burst (W q) N R.b) (burst (W q) N R.c) (v R.a) (v R.b) (v R.c) t := by
  unfold charge
  rw [sum3 h (fun y => v y*burst (W q) N y t)]
  rfl

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
