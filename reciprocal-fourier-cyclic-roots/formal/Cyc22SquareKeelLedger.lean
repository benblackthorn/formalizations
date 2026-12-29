module

public import Cyc22SquareKeelPartition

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

/-- Pair of a profile head and a four-position test set. -/
abbrev Stamp := Head × FourSet

/-- Proposed witnesses only. Order is (high header, four original
low holes). Open headers specify the literal short column triple. -/
@[expose] def plain (i : Fin 6) : Stamp :=
  match i.val with
  | 0 => (⟨none,0,3,6⟩,⟨2,4,7,9⟩)
  | 1 => (⟨none,0,5,8⟩,⟨2,4,7,9⟩)
  | 2 => (⟨none,2,3,7⟩,⟨2,4,7,9⟩)
  | 3 => (⟨none,2,5,6⟩,⟨2,5,6,9⟩)
  | 4 => (⟨none,4,8,9⟩,⟨2,4,7,9⟩)
  | _ => (⟨none,5,6,9⟩,⟨2,5,6,9⟩)

/-- Joint headers specify one of the four non-involutive ratios,
then three original vacancies in ascending order. -/
@[expose] def pinned (i : Fin 15) : Stamp :=
  match i.val with
  | 0 => (⟨some 0,3,4,8⟩,⟨3,4,7,8⟩)
  | 1 => (⟨some 0,3,6,10⟩,⟨2,4,7,9⟩)
  | 2 => (⟨some 0,4,5,7⟩,⟨4,5,6,7⟩)
  | 3 => (⟨some 0,4,9,10⟩,⟨2,3,8,9⟩)
  | 4 => (⟨some 0,6,8,9⟩,⟨2,3,8,9⟩)
  | 5 => (⟨some 0,7,8,10⟩,⟨3,5,6,8⟩)
  | 6 => (⟨some 1,2,5,7⟩,⟨4,5,6,7⟩)
  | 7 => (⟨some 1,4,5,9⟩,⟨2,4,7,9⟩)
  | 8 => (⟨some 1,5,8,10⟩,⟨2,5,6,9⟩)
  | 9 => (⟨some 1,6,8,9⟩,⟨2,5,6,9⟩)
  | 10 => (⟨some 2,3,4,9⟩,⟨2,4,7,9⟩)
  | 11 => (⟨some 3,2,3,8⟩,⟨2,5,6,9⟩)
  | 12 => (⟨some 3,2,6,9⟩,⟨4,5,6,7⟩)
  | 13 => (⟨some 3,3,5,9⟩,⟨4,5,6,7⟩)
  | _ => (⟨some 3,5,6,8⟩,⟨3,5,6,8⟩)

/-- Marked side index of a pinned entry with default four. -/
@[expose] def anchor (i : Fin 15) : Fin 5 := (pinned i).1.side.getD 4

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
