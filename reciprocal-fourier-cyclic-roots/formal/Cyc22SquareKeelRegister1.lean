module

public import Cyc22SquareKeelRegister0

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

/-- Candidate labels only. Rows are kept in input order within each class. -/
@[expose] def steel (i : Fin 42) : Token :=
  match i.val with
  | 0 => (.plain ⟨none,0,4,5,6⟩,⟨0,1,4,8,9⟩)
  | 1 => (.plain ⟨none,0,5,6,7⟩,⟨0,1,4,8,9⟩)
  | 2 => (.plain ⟨none,2,3,4,9⟩,⟨0,1,4,8,9⟩)
  | 3 => (.plain ⟨none,2,4,5,6⟩,⟨0,1,4,5,8⟩)
  | 4 => (.plain ⟨none,2,4,5,6⟩,⟨0,1,8,9,10⟩)
  | 5 => (.plain ⟨none,2,4,5,6⟩,⟨0,2,5,9,10⟩)
  | 6 => (.plain ⟨none,2,4,5,6⟩,⟨0,3,5,6,7⟩)
  | 7 => (.plain ⟨none,2,4,5,6⟩,⟨0,4,7,9,10⟩)
  | 8 => (.plain ⟨none,2,4,5,6⟩,⟨1,2,3,5,8⟩)
  | 9 => (.plain ⟨none,2,4,5,6⟩,⟨1,2,8,9,10⟩)
  | 10 => (.plain ⟨none,2,4,5,6⟩,⟨1,3,8,9,10⟩)
  | 11 => (.plain ⟨none,2,4,5,6⟩,⟨1,4,6,7,8⟩)
  | 12 => (.plain ⟨none,2,4,5,6⟩,⟨1,4,8,9,10⟩)
  | 13 => (.plain ⟨none,2,4,5,6⟩,⟨1,5,8,9,10⟩)
  | 14 => (.plain ⟨none,2,4,5,6⟩,⟨1,6,8,9,10⟩)
  | 15 => (.plain ⟨none,2,4,5,6⟩,⟨1,7,8,9,10⟩)
  | 16 => (.plain ⟨none,2,4,5,6⟩,⟨2,3,7,9,10⟩)
  | 17 => (.plain ⟨none,2,4,5,6⟩,⟨3,4,5,9,10⟩)
  | 18 => (.plain ⟨none,2,5,7,8⟩,⟨0,1,4,8,9⟩)
  | 19 => (.plain ⟨none,2,7,8,9⟩,⟨0,1,4,8,9⟩)
  | 20 => (.plain ⟨none,3,4,6,9⟩,⟨0,1,4,8,9⟩)
  | 21 => (.plain ⟨none,5,6,7,9⟩,⟨0,1,4,5,8⟩)
  | 22 => (.plain ⟨none,5,6,7,9⟩,⟨0,1,8,9,10⟩)
  | 23 => (.plain ⟨none,5,6,7,9⟩,⟨0,2,5,9,10⟩)
  | 24 => (.plain ⟨none,5,6,7,9⟩,⟨0,3,5,6,7⟩)
  | 25 => (.plain ⟨none,5,6,7,9⟩,⟨0,4,7,9,10⟩)
  | 26 => (.plain ⟨none,5,6,7,9⟩,⟨1,2,3,5,8⟩)
  | 27 => (.plain ⟨none,5,6,7,9⟩,⟨1,2,8,9,10⟩)
  | 28 => (.plain ⟨none,5,6,7,9⟩,⟨1,3,8,9,10⟩)
  | 29 => (.plain ⟨none,5,6,7,9⟩,⟨1,4,6,7,8⟩)
  | 30 => (.plain ⟨none,5,6,7,9⟩,⟨1,4,8,9,10⟩)
  | 31 => (.plain ⟨none,5,6,7,9⟩,⟨1,5,8,9,10⟩)
  | 32 => (.plain ⟨none,5,6,7,9⟩,⟨1,6,8,9,10⟩)
  | 33 => (.plain ⟨none,5,6,7,9⟩,⟨1,7,8,9,10⟩)
  | 34 => (.plain ⟨none,5,6,7,9⟩,⟨2,3,7,9,10⟩)
  | 35 => (.plain ⟨none,5,6,7,9⟩,⟨3,4,5,9,10⟩)
  | 36 => (.twin ⟨0,4,⟨5,6,7,8⟩⟩,⟨0,1,4,8,9⟩)
  | 37 => (.twin ⟨0,7,⟨3,4,5,6⟩⟩,⟨0,1,4,8,9⟩)
  | 38 => (.twin ⟨2,5,⟨0,3,6,9⟩⟩,⟨0,1,4,8,9⟩)
  | 39 => (.twin ⟨3,4,⟨0,2,7,9⟩⟩,⟨0,1,4,8,9⟩)
  | 40 => (.twin ⟨6,9,⟨0,2,5,8⟩⟩,⟨0,1,4,8,9⟩)
  | _ => (.twin ⟨7,8,⟨0,2,4,9⟩⟩,⟨0,1,4,8,9⟩)

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
