module

public import Cyc22SquareKeelSafe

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

/-- Optional low set is an upper bound only. The other headers
are not skipped: every increasing low quadruple must fail there. -/
@[expose] def proposal (i : Fin 40) : Head × Option FourSet :=
  match i.val with
  | 0 => ((plain 0).1,some (plain 0).2)
  | 1 => ((plain 1).1,some (plain 1).2)
  | 2 => ((plain 2).1,some (plain 2).2)
  | 3 => ((plain 3).1,some (plain 3).2)
  | 4 => ((plain 4).1,some (plain 4).2)
  | 5 => ((plain 5).1,some (plain 5).2)
  | 6 => ((pinned 0).1,some (pinned 0).2)
  | 7 => ((pinned 1).1,some (pinned 1).2)
  | 8 => ((pinned 2).1,some (pinned 2).2)
  | 9 => ((pinned 3).1,some (pinned 3).2)
  | 10 => ((pinned 4).1,some (pinned 4).2)
  | 11 => ((pinned 5).1,some (pinned 5).2)
  | 12 => ((pinned 6).1,some (pinned 6).2)
  | 13 => ((pinned 7).1,some (pinned 7).2)
  | 14 => ((pinned 8).1,some (pinned 8).2)
  | 15 => ((pinned 9).1,some (pinned 9).2)
  | 16 => ((pinned 10).1,some (pinned 10).2)
  | 17 => ((pinned 11).1,some (pinned 11).2)
  | 18 => ((pinned 12).1,some (pinned 12).2)
  | 19 => ((pinned 13).1,some (pinned 13).2)
  | 20 => ((pinned 14).1,some (pinned 14).2)
  | 21 => (⟨none,4,5,6⟩,none)
  | 22 => (⟨none,5,6,7⟩,none)
  | 23 => (⟨none,2,3,6⟩,none)
  | 24 => (⟨none,5,8,9⟩,none)
  | 25 => (⟨none,2,4,5⟩,none)
  | 26 => (⟨none,6,7,9⟩,none)
  | 27 => (⟨none,2,4,6⟩,none)
  | 28 => (⟨none,5,7,9⟩,none)
  | 29 => (⟨some 1,4,6,10⟩,none)
  | 30 => (⟨some 2,4,6,10⟩,none)
  | 31 => (⟨some 2,7,8,10⟩,none)
  | 32 => (⟨some 2,2,4,8⟩,none)
  | 33 => (⟨some 2,2,6,7⟩,none)
  | 34 => (⟨some 3,2,4,5⟩,none)
  | 35 => (⟨some 3,4,6,10⟩,none)
  | 36 => (⟨some 4,2,6,8⟩,none)
  | 37 => (⟨some 4,5,7,8⟩,none)
  | 38 => (⟨some 4,3,5,9⟩,none)
  | _ => (⟨some 4,3,4,6⟩,none)

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
