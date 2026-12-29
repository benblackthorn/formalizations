module

public import Cyc22SquareKeelEvery65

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

/-- A configuration together with a choice of five slots. -/
abbrev Token := Rig × FiveSlots

/-- Candidate labels only. Rows are kept in input order within each class. -/
@[expose] def wood (i : Fin 38) : Token :=
  match i.val with
  | 0 => (.plain ⟨none,2,4,5,6⟩,⟨0,2,3,4,8⟩)
  | 1 => (.plain ⟨none,2,4,5,6⟩,⟨0,3,5,6,8⟩)
  | 2 => (.plain ⟨none,2,4,5,6⟩,⟨0,3,7,8,9⟩)
  | 3 => (.plain ⟨none,2,4,5,6⟩,⟨1,2,5,8,9⟩)
  | 4 => (.plain ⟨none,2,4,5,6⟩,⟨1,3,4,5,9⟩)
  | 5 => (.plain ⟨none,2,4,5,6⟩,⟨1,5,6,7,9⟩)
  | 6 => (.plain ⟨none,2,4,5,6⟩,⟨2,3,6,9,10⟩)
  | 7 => (.plain ⟨none,2,4,5,6⟩,⟨2,4,5,6,10⟩)
  | 8 => (.plain ⟨none,2,4,5,6⟩,⟨2,6,7,8,10⟩)
  | 9 => (.plain ⟨none,2,5,7,8⟩,⟨0,2,3,8,9⟩)
  | 10 => (.plain ⟨none,3,4,6,9⟩,⟨0,2,3,8,9⟩)
  | 11 => (.plain ⟨none,5,6,7,9⟩,⟨0,2,3,4,8⟩)
  | 12 => (.plain ⟨none,5,6,7,9⟩,⟨0,3,5,6,8⟩)
  | 13 => (.plain ⟨none,5,6,7,9⟩,⟨0,3,7,8,9⟩)
  | 14 => (.plain ⟨none,5,6,7,9⟩,⟨1,2,5,8,9⟩)
  | 15 => (.plain ⟨none,5,6,7,9⟩,⟨1,3,4,5,9⟩)
  | 16 => (.plain ⟨none,5,6,7,9⟩,⟨1,5,6,7,9⟩)
  | 17 => (.plain ⟨none,5,6,7,9⟩,⟨2,3,6,9,10⟩)
  | 18 => (.plain ⟨none,5,6,7,9⟩,⟨2,4,5,6,10⟩)
  | 19 => (.plain ⟨none,5,6,7,9⟩,⟨2,6,7,8,10⟩)
  | 20 => (.twin ⟨0,4,⟨2,5,8,9⟩⟩,⟨0,1,5,6,10⟩)
  | 21 => (.twin ⟨0,7,⟨2,3,6,9⟩⟩,⟨0,1,5,6,10⟩)
  | 22 => (.twin ⟨2,4,⟨0,3,5,8⟩⟩,⟨2,3,4,6,7⟩)
  | 23 => (.twin ⟨2,4,⟨0,3,5,8⟩⟩,⟨4,5,7,8,9⟩)
  | 24 => (.twin ⟨2,5,⟨3,4,7,9⟩⟩,⟨0,1,3,8,10⟩)
  | 25 => (.twin ⟨2,5,⟨0,3,4,8⟩⟩,⟨2,3,4,6,7⟩)
  | 26 => (.twin ⟨2,5,⟨0,3,4,8⟩⟩,⟨4,5,7,8,9⟩)
  | 27 => (.twin ⟨3,7,⟨0,2,6,8⟩⟩,⟨0,1,5,6,10⟩)
  | 28 => (.twin ⟨4,5,⟨0,2,3,8⟩⟩,⟨2,3,4,6,7⟩)
  | 29 => (.twin ⟨4,5,⟨0,2,3,8⟩⟩,⟨4,5,7,8,9⟩)
  | 30 => (.twin ⟨4,8,⟨0,3,5,9⟩⟩,⟨0,1,5,6,10⟩)
  | 31 => (.twin ⟨6,7,⟨0,3,8,9⟩⟩,⟨2,3,4,6,7⟩)
  | 32 => (.twin ⟨6,7,⟨0,3,8,9⟩⟩,⟨4,5,7,8,9⟩)
  | 33 => (.twin ⟨6,9,⟨2,4,7,8⟩⟩,⟨0,1,3,8,10⟩)
  | 34 => (.twin ⟨6,9,⟨0,3,7,8⟩⟩,⟨2,3,4,6,7⟩)
  | 35 => (.twin ⟨6,9,⟨0,3,7,8⟩⟩,⟨4,5,7,8,9⟩)
  | 36 => (.twin ⟨7,9,⟨0,3,6,8⟩⟩,⟨2,3,4,6,7⟩)
  | _ => (.twin ⟨7,9,⟨0,3,6,8⟩⟩,⟨4,5,7,8,9⟩)

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
