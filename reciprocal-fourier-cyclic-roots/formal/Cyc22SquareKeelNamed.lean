module

public import Cyc22SquareKeelOrderFour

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

/-- Optional choice of one of five marked sides. -/
abbrev Kind := Option (Fin 5)

/-- Optional side and three positions determining a size-six profile. -/
structure Head where
  /-- Optional marked side in the size-six profile head. -/
  side : Kind
  /-- First ordered key in the size-six head. -/
  i : Key
  /-- Second ordered key in the size-six head. -/
  j : Key
  /-- Third ordered key in the size-six head. -/
  w : Key

instance : DecidableEq Head := fun x y =>
  decidable_of_iff (x.side = y.side ∧ x.i = y.i ∧ x.j = y.j ∧ x.w = y.w) (by
    constructor
    · cases x
      cases y
      simp
    · rintro rfl
      exact ⟨rfl,rfl,rfl,rfl⟩)

/-- Profile with fixed holes or a marked normalized triple according to the head. -/
@[expose] def Head.profile (a : Head) : Profile :=
  match a.side with
  | none => ⟨false,1,10,0,{a.i,a.j,a.w}⟩
  | some r => ⟨true,a.i,a.j,a.w,prongs r⟩

/-- Strict increase of the three keys of the head. -/
@[expose] def Head.sorted (a : Head) : Prop := a.i.val<a.j.val ∧ a.j.val<a.w.val

instance (a : Head) : Decidable (a.sorted) := by unfold Head.sorted; infer_instance

/-- Sorted head satisfying the profile conditions with first set size six. -/
@[expose] def Head.ok (a : Head) : Prop := a.sorted ∧ a.profile.check 6

instance (a : Head) : Decidable (a.ok) := by unfold Head.ok; infer_instance

/-- Initial secant test on the three positions prescribed by the head. -/
@[expose] def Head.first (a : Head) : Key :=
  match a.side with
  | none => secant (vane a.profile.M) a.i a.j a.w
  | some r => secant (vane a.profile.M) 0 1 (ratioWord r)

/-- Validity of the profile head with an ascending quadruple. -/
@[expose] def sortedData (a : Head) (Z : FourSet) : Prop := a.ok ∧ ascending Z

instance (a : Head) (Z : FourSet) : Decidable (sortedData a Z) := by
  unfold sortedData
  infer_instance

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
