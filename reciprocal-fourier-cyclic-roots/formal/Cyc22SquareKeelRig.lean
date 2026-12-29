module

public import Cyc22SquareKeelExactRead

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

/-- A configuration given either by a loose plan or by a pair with four holes. -/
inductive Rig where
  | plain (a : Loose.Plan)
  | twin (a : Twin)

instance : DecidableEq Rig
  | .plain x, .plain y => decidable_of_iff (x = y) (by simp)
  | .twin x, .twin y => decidable_of_iff (x = y) (by simp)
  | .plain _, .twin _ => isFalse (by simp)
  | .twin _, .plain _ => isFalse (by simp)

/-- The dock associated with a plain or twin configuration. -/
@[expose] def Rig.dock : Rig → Dock
  | .plain a => firstDock a.profile
  | .twin a => a.dock

/-- The first key set of the configuration. -/
@[expose] def Rig.M : Rig → Finset Key
  | .plain a => a.profile.M
  | .twin a => a.M

/-- The second key set, obtained from the associated dock. -/
@[expose] def Rig.N (p : Rig) := p.dock.N

/-- The four nodes of the configuration. -/
@[expose] def Rig.nodes : Rig → FourSet
  | .plain a => a.nodes
  | .twin a => a.nodes

/-- The validity condition for the underlying plan or pair. -/
@[expose] def Rig.ok : Rig → Prop
  | .plain a => a.ok
  | .twin a => a.ok

instance (p : Rig) : Decidable p.ok := by cases p <;> unfold Rig.ok <;> infer_instance

/-- Exactly the single-common sheet needs a full, signed high scale. -/
@[expose] def Rig.full : Rig → Bool
  | .plain a => a.side.isSome
  | .twin _ => false

/-- Evaluate the four-node area test with the vane of M and the square function. -/
@[expose] def Rig.prune (p : Rig) :=
  area (vane p.M) (fun t => t^2) p.nodes.a p.nodes.b p.nodes.c p.nodes.d

theorem actual_sizes {p : Rig} (h : p.ok) :
    p.M.card=5 ∧ p.N.card=4 ∧ (p.M∩p.N).card≤2 := by
  cases p with
  | plain a =>
    obtain ⟨x,y,v⟩ := Loose.plan_size (a:=a) h
    exact ⟨x,y,Nat.le_trans v (by decide)⟩
  | twin a =>
    change a.ok at h
    refine ⟨h.2.2.1,h.2.2.2.1,?_⟩
    change (a.M∩a.N).card≤2
    rw [h.2.2.2.2.1]; decide

theorem rig_rank {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {p : Rig} {Z : FiveSlots} (b : Bool) (k : p.ok) (z : rising Z) :
    (block q (bed false Z.keysᶜ (row3 (Harbor.anchor b))) (bed false p.M p.N)).rank<9 ↔
    trueFive (W q) p.dock (Harbor.anchor b) Z=0 := by
  cases p with
  | plain a => exact first_rank (a:=a) hq (Harbor.every_anchor b) k z
  | twin a => exact twin_rank (a:=a) hq (Harbor.every_anchor b) k z

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
