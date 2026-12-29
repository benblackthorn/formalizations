module

public import Cyc22SquareKeelZeroA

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

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem vanish_plain_3 : allExact (plain 3) := by
  intro t
  rcases slot_cases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem vanish_plain_4 : allExact (plain 4) := by
  intro t
  rcases slot_cases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem vanish_plain_5 : allExact (plain 5) := by
  intro t
  rcases slot_cases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem plain_exact (i : Fin 6) : complete (plain i).1.profile (plain i).2=true := by
  unfold complete
  apply decide_eq_true
  change allExact (plain i)
  rcases plain_cases i with rfl|rfl|rfl|rfl|rfl|rfl
  · exact vanish_plain_0
  · exact vanish_plain_1
  · exact vanish_plain_2
  · exact vanish_plain_3
  · exact vanish_plain_4
  · exact vanish_plain_5

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
