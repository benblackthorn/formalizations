module

public import Cyc22SquareTenRatios

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

/-- Rows agreeing with the reference character row at zero and one. -/
@[expose] def neighbors (a : Z) : Finset Z := Finset.univ.filter fun h =>
  Chi.entry h 0 = Chi.entry a 0 ∧ Chi.entry h 1 = Chi.entry a 1

private def anchors (b : Bool) : Finset Z := (panel b).1

theorem neighbors_small : ∀ a : Z,
    (neighbors a).card < 3 ∨ neighbors a = (panel false).1 := by
  change ∀ a : Z, (neighbors a).card < 3 ∨ neighbors a = anchors false
  decide +kernel

/-- First character position, two or ten according to the branch. -/
@[expose] def x0 (t : Bool) : Z := if t then 2 else 10
/-- Second character position, three or zero according to the branch. -/
@[expose] def x1 (t : Bool) : Z := if t then 3 else 0
/-- Third character position, six or one according to the branch. -/
@[expose] def x2 (t : Bool) : Z := if t then 6 else 1
/-- Set of the three branch-specific character positions. -/
@[expose] def triple (t : Bool) : Finset Z := {x0 t,x1 t,x2 t}

/-- Rows agreeing with the reference row at all three character positions. -/
@[expose] def equalRows (t : Bool) (a : Z) : Finset Z := Finset.univ.filter fun i =>
  Chi.entry i (x0 t) = Chi.entry a (x0 t) ∧
  Chi.entry i (x1 t) = Chi.entry a (x1 t) ∧
  Chi.entry i (x2 t) = Chi.entry a (x2 t)

/-- Boolean test of proportional character jumps on a pair of columns. -/
@[expose] def aligned (a h i y z : Z) : Bool :=
  decide (jump a h y * jump a i z = jump a h z * jump a i y)

/-- Rows passing all three pairwise alignment tests for the selected triple. -/
@[expose] def chord (t : Bool) (a i : Z) : Finset Z := Finset.univ.filter fun h =>
  aligned a h i (x0 t) (x1 t) = true ∧ aligned a h i (x0 t) (x2 t) = true ∧
    aligned a h i (x1 t) (x2 t) = true

theorem tiny : ∀ (t : Bool) (a : Z), (equalRows t a).card < 4 := by decide

/-- Fix the anchor before checking the eleven possible second profiles. -/
theorem short_chord (t : Bool) (a : Z) :
    ∀ i : Z, i ∉ equalRows t a →
      (chord t a i).card < 4 ∨ (t=true ∧ chord t a i = (panel true).1) := by
  change ∀ i : Z, i ∉ equalRows t a →
      (chord t a i).card < 4 ∨ (t=true ∧ chord t a i = anchors true)
  have all : ∀ b : Z, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨
      b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by decide
  rcases all a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases t <;> decide +kernel

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
