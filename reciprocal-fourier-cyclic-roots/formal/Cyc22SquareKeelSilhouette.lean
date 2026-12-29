module

public import Cyc22SquareKeelHook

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

/-- Plan paired with a four-position test set. -/
abbrev Voucher := Plan × FourSet

/-- Proposed addresses only. The first array retains each *distinct*
low four-set with a repeated high short set. -/
@[expose] def dry (i : Fin 84) : Voucher :=
  match i.val with
  | 0 => (⟨none,0,2,3,4⟩,⟨3,5,6,8⟩)
  | 1 => (⟨none,0,2,4,7⟩,⟨2,4,7,9⟩)
  | 2 => (⟨none,0,2,5,9⟩,⟨2,4,7,9⟩)
  | 3 => (⟨none,0,2,6,9⟩,⟨2,4,7,9⟩)
  | 4 => (⟨none,0,3,4,6⟩,⟨2,4,7,9⟩)
  | 5 => (⟨none,0,3,4,8⟩,⟨3,4,7,8⟩)
  | 6 => (⟨none,0,3,7,8⟩,⟨3,4,7,8⟩)
  | 7 => (⟨none,0,4,7,9⟩,⟨2,4,7,9⟩)
  | 8 => (⟨none,0,5,7,8⟩,⟨2,4,7,9⟩)
  | 9 => (⟨none,0,7,8,9⟩,⟨3,5,6,8⟩)
  | 10 => (⟨none,2,3,5,8⟩,⟨2,4,7,9⟩)
  | 11 => (⟨none,2,3,7,9⟩,⟨2,4,7,9⟩)
  | 12 => (⟨none,2,3,8,9⟩,⟨0,1,4,7⟩)
  | 13 => (⟨none,2,3,8,9⟩,⟨0,2,4,7⟩)
  | 14 => (⟨none,2,3,8,9⟩,⟨0,3,4,7⟩)
  | 15 => (⟨none,2,3,8,9⟩,⟨0,4,5,7⟩)
  | 16 => (⟨none,2,3,8,9⟩,⟨0,4,6,7⟩)
  | 17 => (⟨none,2,3,8,9⟩,⟨0,4,7,8⟩)
  | 18 => (⟨none,2,3,8,9⟩,⟨0,4,7,9⟩)
  | 19 => (⟨none,2,3,8,9⟩,⟨0,4,7,10⟩)
  | 20 => (⟨none,2,4,5,6⟩,⟨0,1,3,8⟩)
  | 21 => (⟨none,2,4,5,6⟩,⟨0,2,3,4⟩)
  | 22 => (⟨none,2,4,5,6⟩,⟨0,2,3,8⟩)
  | 23 => (⟨none,2,4,5,6⟩,⟨0,2,4,8⟩)
  | 24 => (⟨none,2,4,5,6⟩,⟨0,3,4,8⟩)
  | 25 => (⟨none,2,4,5,6⟩,⟨0,3,5,6⟩)
  | 26 => (⟨none,2,4,5,6⟩,⟨0,3,5,8⟩)
  | 27 => (⟨none,2,4,5,6⟩,⟨0,3,6,8⟩)
  | 28 => (⟨none,2,4,5,6⟩,⟨0,3,7,8⟩)
  | 29 => (⟨none,2,4,5,6⟩,⟨0,3,7,9⟩)
  | 30 => (⟨none,2,4,5,6⟩,⟨0,3,8,9⟩)
  | 31 => (⟨none,2,4,5,6⟩,⟨0,3,8,10⟩)
  | 32 => (⟨none,2,4,5,6⟩,⟨0,5,6,8⟩)
  | 33 => (⟨none,2,4,5,6⟩,⟨0,7,8,9⟩)
  | 34 => (⟨none,2,4,5,6⟩,⟨1,5,6,7⟩)
  | 35 => (⟨none,2,4,5,6⟩,⟨1,5,6,9⟩)
  | 36 => (⟨none,2,4,5,6⟩,⟨1,5,7,9⟩)
  | 37 => (⟨none,2,4,5,6⟩,⟨1,6,7,9⟩)
  | 38 => (⟨none,2,4,5,6⟩,⟨2,3,4,8⟩)
  | 39 => (⟨none,2,4,5,6⟩,⟨2,4,5,6⟩)
  | 40 => (⟨none,2,4,5,6⟩,⟨2,4,5,10⟩)
  | 41 => (⟨none,2,4,5,6⟩,⟨2,4,6,10⟩)
  | 42 => (⟨none,2,4,5,6⟩,⟨2,4,7,9⟩)
  | 43 => (⟨none,2,4,5,6⟩,⟨2,5,6,10⟩)
  | 44 => (⟨none,2,4,5,6⟩,⟨3,5,6,8⟩)
  | 45 => (⟨none,2,4,5,6⟩,⟨3,7,8,9⟩)
  | 46 => (⟨none,2,4,5,6⟩,⟨4,5,6,10⟩)
  | 47 => (⟨none,2,4,5,6⟩,⟨5,6,7,9⟩)
  | 48 => (⟨none,2,4,8,9⟩,⟨2,4,7,9⟩)
  | 49 => (⟨none,2,6,7,8⟩,⟨2,4,7,9⟩)
  | 50 => (⟨none,2,6,7,8⟩,⟨3,5,6,8⟩)
  | 51 => (⟨none,3,4,5,7⟩,⟨2,4,7,9⟩)
  | 52 => (⟨none,3,4,5,9⟩,⟨2,4,7,9⟩)
  | 53 => (⟨none,3,4,5,9⟩,⟨3,5,6,8⟩)
  | 54 => (⟨none,3,6,8,9⟩,⟨2,4,7,9⟩)
  | 55 => (⟨none,4,6,7,8⟩,⟨2,4,7,9⟩)
  | 56 => (⟨none,5,6,7,9⟩,⟨0,1,3,8⟩)
  | 57 => (⟨none,5,6,7,9⟩,⟨0,2,3,4⟩)
  | 58 => (⟨none,5,6,7,9⟩,⟨0,2,3,8⟩)
  | 59 => (⟨none,5,6,7,9⟩,⟨0,2,4,8⟩)
  | 60 => (⟨none,5,6,7,9⟩,⟨0,3,4,8⟩)
  | 61 => (⟨none,5,6,7,9⟩,⟨0,3,5,6⟩)
  | 62 => (⟨none,5,6,7,9⟩,⟨0,3,5,8⟩)
  | 63 => (⟨none,5,6,7,9⟩,⟨0,3,6,8⟩)
  | 64 => (⟨none,5,6,7,9⟩,⟨0,3,7,8⟩)
  | 65 => (⟨none,5,6,7,9⟩,⟨0,3,7,9⟩)
  | 66 => (⟨none,5,6,7,9⟩,⟨0,3,8,9⟩)
  | 67 => (⟨none,5,6,7,9⟩,⟨0,3,8,10⟩)
  | 68 => (⟨none,5,6,7,9⟩,⟨0,5,6,8⟩)
  | 69 => (⟨none,5,6,7,9⟩,⟨0,7,8,9⟩)
  | 70 => (⟨none,5,6,7,9⟩,⟨1,5,6,7⟩)
  | 71 => (⟨none,5,6,7,9⟩,⟨1,5,6,9⟩)
  | 72 => (⟨none,5,6,7,9⟩,⟨1,5,7,9⟩)
  | 73 => (⟨none,5,6,7,9⟩,⟨1,6,7,9⟩)
  | 74 => (⟨none,5,6,7,9⟩,⟨2,3,4,8⟩)
  | 75 => (⟨none,5,6,7,9⟩,⟨2,4,5,6⟩)
  | 76 => (⟨none,5,6,7,9⟩,⟨2,4,5,10⟩)
  | 77 => (⟨none,5,6,7,9⟩,⟨2,4,6,10⟩)
  | 78 => (⟨none,5,6,7,9⟩,⟨2,4,7,9⟩)
  | 79 => (⟨none,5,6,7,9⟩,⟨2,5,6,10⟩)
  | 80 => (⟨none,5,6,7,9⟩,⟨3,5,6,8⟩)
  | 81 => (⟨none,5,6,7,9⟩,⟨3,7,8,9⟩)
  | 82 => (⟨none,5,6,7,9⟩,⟨4,5,6,10⟩)
  | _ => (⟨none,5,6,7,9⟩,⟨5,6,7,9⟩)

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
