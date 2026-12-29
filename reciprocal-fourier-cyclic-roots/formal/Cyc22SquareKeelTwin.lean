module

public import Cyc22SquareKeelDockRank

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

/-- Two shared keys already centered and scaled. The other short high
keys are ordered independently of the four true vacancy keys. -/
structure Twin where
  /-- First free node of a twin configuration. -/
  x : Key
  /-- Second free node of a twin configuration. -/
  y : Key
  /-- Four holes specified by the twin configuration. -/
  holes : FourSet

instance : DecidableEq Twin := fun x y =>
  decidable_of_iff (x.x = y.x ∧ x.y = y.y ∧ x.holes = y.holes) (by
    constructor
    · cases x
      cases y
      simp
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩)

/-- Node quadruple formed from one, ten and the two free nodes. -/
@[expose] def Twin.nodes (a : Twin) : FourSet := ⟨1,10,a.x,a.y⟩
/-- Set underlying the four twin nodes. -/
@[expose] def Twin.N (a : Twin) := a.nodes.keys
/-- Distinguished pair together with the keys outside the nodes and holes. -/
@[expose] def Twin.M (a : Twin) := Pair.Y ∪ (a.N∪a.holes.keys)ᶜ

/-- Dock using the first two twin holes and the other two as a double tail. -/
@[expose] def Twin.dock (a : Twin) : Dock :=
  ⟨a.N,a.holes.a,a.holes.b,.both a.holes.c a.holes.d⟩

/-- Order, cardinality and complement conditions for a twin configuration. -/
@[expose] def Twin.ok (a : Twin) : Prop :=
  a.x.val<a.y.val ∧ ascending a.holes ∧ a.M.card=5 ∧ a.N.card=4 ∧
    a.M∩a.N=Pair.Y ∧ (a.M∪a.N)ᶜ=a.holes.keys

instance (a : Twin) : Decidable a.ok := by unfold Twin.ok; infer_instance

theorem twin_fits {a : Twin} (h : a.ok) : a.dock.fits a.M := by
  have e := Loose.distinct4 h.2.1
  exact ⟨e.ab,by simp [Twin.dock,Tail.free,e.ac,e.ad],
    by simp [Twin.dock,Tail.free,e.bc,e.bd],e.cd,h.2.2.2.2.2,h.2.2.2.2.1⟩

theorem first_rank {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {a : Loose.Plan} {R : Harbor.Trine} {Z : FiveSlots}
    (r : Harbor.separates R) (ok : a.ok) (z : rising Z) :
    (block q (bed false Z.keysᶜ (row3 R)) (bed false a.profile.M a.profile.N)).rank<9 ↔
      trueFive (W q) (firstDock a.profile) R Z=0 :=
  dock_rank (D:=firstDock a.profile) hq r z (first_fits ok.2)

theorem twin_rank {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {a : Twin} {R : Harbor.Trine} {Z : FiveSlots}
    (r : Harbor.separates R) (ok : a.ok) (z : rising Z) :
    (block q (bed false Z.keysᶜ (row3 R)) (bed false a.M a.N)).rank<9 ↔
      trueFive (W q) a.dock R Z=0 :=
  dock_rank (D:=a.dock) hq r z (twin_fits ok)

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
