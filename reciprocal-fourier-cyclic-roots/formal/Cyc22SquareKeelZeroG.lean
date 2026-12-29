module

public import Cyc22SquareKeelZeroF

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

theorem vanish_pinned_12 : allExact (pinned 12) := by
  intro t
  rcases slot_cases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem vanish_pinned_13 : allExact (pinned 13) := by
  intro t
  rcases slot_cases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem vanish_pinned_14 : allExact (pinned 14) := by
  intro t
  rcases slot_cases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem pinned_exact (i : Fin 15) : complete (pinned i).1.profile (pinned i).2=true := by
  unfold complete
  apply decide_eq_true
  change allExact (pinned i)
  rcases pinned_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact vanish_pinned_0
  · exact vanish_pinned_1
  · exact vanish_pinned_2
  · exact vanish_pinned_3
  · exact vanish_pinned_4
  · exact vanish_pinned_5
  · exact vanish_pinned_6
  · exact vanish_pinned_7
  · exact vanish_pinned_8
  · exact vanish_pinned_9
  · exact vanish_pinned_10
  · exact vanish_pinned_11
  · exact vanish_pinned_12
  · exact vanish_pinned_13
  · exact vanish_pinned_14

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
