module

public import Cyc22SquareKeelWind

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

theorem common_chart (b : Bool) {S : Finset Key} {h : Key}
    (s : S.card=4) (k : h∈S) :
    ∃ (x : FullFrame) (i : Fin 12),x.1=b ∧ x.2.1=h ∧
      travel (fullMap x) (reed i).keys=S := by
  obtain ⟨V,hV⟩ := back_image (shift h) S
  have v : V.card=4 := by rw [←moved_card (shift h) V,hV,s]
  have m : 0∈V := by
    rw [←at_key (shift h) V 0,hV]
    simpa [shift,moveKey] using k
  obtain ⟨i,j,r⟩ := centered_cover v m
  refine ⟨(b,h,j),i,rfl,rfl,?_⟩
  rw [project]
  change travel (shift h) (blown i j)=S
  rw [r,hV]

theorem distinct4 {Z : FourSet} (h : ascending Z) : Four Z.a Z.b Z.c Z.d :=
  ⟨(asc_keys h).2,
    fun k => ne_of_lt (lt_trans h.1 h.2.1) (congrArg ZMod.val k),
    fun k => ne_of_lt (lt_trans h.1 (lt_trans h.2.1 h.2.2)) (congrArg ZMod.val k),
    fun k => ne_of_lt h.2.1 (congrArg ZMod.val k),
    fun k => ne_of_lt (lt_trans h.2.1 h.2.2) (congrArg ZMod.val k),
    fun k => ne_of_lt h.2.2 (congrArg ZMod.val k)⟩

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
