module

public import Cyc22SquareKeelRegister2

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
@[expose] def reedSkew (i : Fin 8) : Token :=
  match i.val with
  | 0 => (.plain ⟨some 1,3,6,10,0⟩,⟨0,1,4,8,9⟩)
  | 1 => (.plain ⟨some 3,6,8,10,0⟩,⟨0,1,4,8,9⟩)
  | 2 => (.plain ⟨some 4,4,5,6,0⟩,⟨0,1,4,8,9⟩)
  | 3 => (.plain ⟨some 4,4,5,7,0⟩,⟨0,1,4,8,9⟩)
  | 4 => (.plain ⟨some 4,4,6,7,0⟩,⟨0,1,4,8,9⟩)
  | 5 => (.plain ⟨some 4,5,6,7,0⟩,⟨0,1,4,8,9⟩)
  | 6 => (.plain ⟨some 5,3,7,10,0⟩,⟨0,1,4,8,9⟩)
  | _ => (.plain ⟨some 10,2,5,9,0⟩,⟨0,1,4,8,9⟩)

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
