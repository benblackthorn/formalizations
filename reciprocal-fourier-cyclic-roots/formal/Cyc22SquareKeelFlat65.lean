module

public import Cyc22SquareKeelListsBack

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

/-- Exact flatness is a second, independent rejection criterion. It is
not a claim that even ten residue zeros imply a complex zero. -/
@[expose] def flat65 (p : Rig) (Z : FiveSlots) (b : Bool) : Bool :=
  let I := integral5 p.dock (Harbor.anchor b) Z
  decide (∀ t : Key,I t=I (Fin.last 10))

theorem flat_needed {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {p : Rig} {Z : FiveSlots} {b : Bool}
    (h : trueFive (W q) p.dock (Harbor.anchor b) Z=0) : flat65 p Z b=true := by
  let I := integral5 p.dock (Harbor.anchor b) Z
  have e : Shared93.Jet.ev q I=0 :=
    (integral5_mass (original_wave hq) p.dock (Harbor.anchor b) Z).trans h
  exact decide_eq_true (show ∀ t : Key,I t=I (Fin.last 10) from Shared93.Jet.flat hq I e)

theorem rig_flat {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {p : Rig} {Z : FiveSlots} {b : Bool} (k : p.ok) (z : rising Z)
    (e : (block q (bed false Z.keysᶜ (row3 (Harbor.anchor b)))
      (bed false p.M p.N)).rank<9) : flat65 p Z b=true :=
  flat_needed hq ((rig_rank hq b k z).mp e)

theorem print65_flat {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {x : Crew} {y : Reel} {p : Rig} {Z : FiveSlots} (k : p.ok) (z : rising Z)
    (m : print65 x y p Z ∈ tier q 6 5) :
    flat65 p Z (rowMode x)=true := by
  rw [read65 q x y k z,front65,rear65,bed_rank hq] at m
  exact rig_flat (twist_primitive hq _ _) k z m

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
