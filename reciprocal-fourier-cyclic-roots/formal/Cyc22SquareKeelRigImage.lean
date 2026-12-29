module

public import Cyc22SquareKeelRigFilter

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

/-- No equality of a single residue image gives a complex zero. -/
@[expose] def test5 (D : Dock) (R : Harbor.Trine) (Z : FiveSlots) : Bool :=
  decide (trueFive (ray 1) D R Z=0) &&
  decide (trueFive (ray 2) D R Z=0) &&
  decide (trueFive (ray 3) D R Z=0) &&
  decide (trueFive (ray 4) D R Z=0) &&
  decide (trueFive (ray 5) D R Z=0) &&
  decide (trueFive (ray 6) D R Z=0) &&
  decide (trueFive (ray 7) D R Z=0) &&
  decide (trueFive (ray 8) D R Z=0) &&
  decide (trueFive (ray 9) D R Z=0) &&
  decide (trueFive (ray 10) D R Z=0)

theorem every_image {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {D : Dock} {R : Harbor.Trine} {Z : FiveSlots}
    (h : trueFive (W q) D R Z=0) : test5 D R Z=true := by
  have a : ∀ t : Key,t≠0 → trueFive (ray t) D R Z=0 :=
    fun t n => any_image (ray_wave t) (ray_zero n) hq h
  simp [test5,a 1 (by decide),
    a 2 (by decide),
    a 3 (by decide),
    a 4 (by decide),
    a 5 (by decide),
    a 6 (by decide),
    a 7 (by decide),
    a 8 (by decide),
    a 9 (by decide),
    a 10 (by decide)]

/-- The five-slot test for the dock of p and the anchor selected by b. -/
@[expose] def shadow (p : Rig) (Z : FiveSlots) (b : Bool) :=
  test5 p.dock (Harbor.anchor b) Z

/-- The bin test on all five slots with the given dock and anchor. -/
@[expose] def stamp (p : Rig) (Z : FiveSlots) (b : Bool) :=
  allBins p.dock (Harbor.anchor b) Z

theorem rig_necessary {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {p : Rig} {Z : FiveSlots} {b : Bool} (k : p.ok) (z : rising Z)
    (e : (block q (bed false Z.keysᶜ (row3 (Harbor.anchor b)))
      (bed false p.M p.N)).rank<9) : p.prune=0 ∧ shadow p Z b=true := by
  have h := (rig_rank hq b k z).mp e
  exact ⟨leading_cut (b:=b) (p:=p) hq k z h,every_image hq h⟩

theorem rig_sufficient {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {p : Rig} {Z : FiveSlots} {b : Bool} (k : p.ok) (z : rising Z)
    (e : stamp p Z b=true) : (block q (bed false Z.keysᶜ (row3 (Harbor.anchor b)))
      (bed false p.M p.N)).rank<9 :=
  (rig_rank hq b k z).mpr (affirmative hq e)

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
