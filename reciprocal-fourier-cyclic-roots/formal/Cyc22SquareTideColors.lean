module

public import Cyc22SquareTideEqual

public section

open Cyc22.Rect.Grading.Regular.Singleton.Panel.Parade.Hub.InColors.Gallery.Harbor
  renaming key_cases → slot_cases

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Five nonzero square keys in the width-ten partition. -/
@[expose] def pale : Finset Key := {1,3,4,5,9}
/-- Five nonsquare keys in the width-ten partition. -/
@[expose] def dark : Finset Key := {2,6,7,8,10}

/-- Closure of the set of keys under negation. -/
@[expose] def symmetricKeys (A : Finset Key) : Prop := ∀ t∈A,-t∈A
/-- Containment in one of the two quadratic classes. -/
@[expose] def oneColor (A : Finset Key) : Prop := A⊆pale ∨ A⊆dark
/-- Equality with one of the two quadratic classes. -/
@[expose] def fullColor (A : Finset Key) : Prop := A=pale ∨ A=dark

instance (A : Finset Key) : Decidable (symmetricKeys A) := by
  unfold symmetricKeys
  infer_instance
instance (A : Finset Key) : Decidable (oneColor A) := by
  unfold oneColor
  infer_instance
instance (A : Finset Key) : Decidable (fullColor A) := by
  unfold fullColor
  infer_instance

/-- Five successive terms of a geometric progression of residue keys. -/
@[expose] def runFive (d x : Key) : Finset Key :=
  {x,d*x,d*(d*x),d*(d*(d*x)),d*(d*(d*(d*x)))}

theorem test_cycle : ∀ d x : Key,d≠0 → d≠1 → d≠ -1 → x≠0 →
    (runFive d x).card=5 ∧
    (d*(d*(d*(d*(d*x))))∈runFive d x →
      d∈pale ∧ fullColor (runFive d x)) := by
  intro d
  rcases slot_cases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem pair_symmetry : ∀ a b : Key,a≠0 → b≠0 → a≠b →
    (symmetricKeys {a,b} ↔ b = -a) := by decide +kernel

theorem ratio_color : ∀ a d : Key,a≠0 → d∈pale → oneColor {a,d*a} := by decide +kernel

theorem same_color : ∀ a b : Key,oneColor {a,b} →
    silhouette pale a=silhouette pale b ∧ silhouette dark a=silhouette dark b := by
  intro a
  rcases slot_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem exclusive : ∀ a b : Key, a≠b → symmetricKeys {a,b} → ¬oneColor {a,b} := by
  decide +kernel

end Tide
end Regular
end Grading
end Cyc22.Rect
