module

public import Cyc22SquareKeelCore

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

/-- Open: i,j,w,t are the actual four short keys, and the holes
are 1 and −1. Joint: i,j,w are the three actual holes, t is the
canonical unused padding zero, and the short keys come from reed. -/
structure Plan where
  /-- Optional choice among the twelve marked sides of a plan. -/
  side : Option (Fin 12)
  /-- First ordered position in the loose plan. -/
  i : Key
  /-- Second ordered position in the loose plan. -/
  j : Key
  /-- Third ordered position in the loose plan. -/
  w : Key
  /-- Fourth position of an unmarked plan, set to zero when marked. -/
  t : Key

instance : DecidableEq Plan := fun x y =>
  decidable_of_iff (x.side = y.side ∧ x.i = y.i ∧ x.j = y.j ∧ x.w = y.w ∧ x.t = y.t) (by
    constructor
    · cases x
      cases y
      simp
    · rintro rfl
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩)

/-- Plan nodes taken from the entries or from the marked side. -/
@[expose] def Plan.nodes (a : Plan) : FourSet :=
  match a.side with
  | none => ⟨a.i,a.j,a.w,a.t⟩
  | some r => reed r

/-- Profile built from the node set and the mark-dependent holes. -/
@[expose] def Plan.profile (a : Plan) : Profile :=
  match a.side with
  | none => ⟨false,1,10,0,a.nodes.keys⟩
  | some _ => ⟨true,a.i,a.j,a.w,a.nodes.keys⟩

/-- Increasing plan entries with zero in the fourth slot of a marked plan. -/
@[expose] def Plan.order (a : Plan) : Prop :=
  a.i.val<a.j.val ∧ a.j.val<a.w.val ∧
    (if a.side.isSome then a.t=0 else a.w.val<a.t.val)

instance (a : Plan) : Decidable (a.order) := by unfold Plan.order; infer_instance

/-- Ordered plan with first profile set of size five satisfying the profile conditions. -/
@[expose] def Plan.ok (a : Plan) : Prop := a.order ∧ a.profile.check 5

instance (a : Plan) : Decidable (a.ok) := by unfold Plan.ok; infer_instance

/-- Secant area of the profile factor and its coordinate multiple at the four nodes. -/
@[expose] def Plan.test (a : Plan) : Key :=
  area (vane a.profile.M) (fun z => vane a.profile.M z*z)
    a.nodes.a a.nodes.b a.nodes.c a.nodes.d

/-- Plan validity together with increasing order of the four test positions. -/
@[expose] def usable (a : Plan) (Z : FourSet) : Prop := a.ok ∧ ascending Z

instance (a : Plan) (Z : FourSet) : Decidable (usable a Z) := by
  unfold usable
  infer_instance

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
