module

public import Cyc22SquareKeelBarsW00
public import Cyc22SquareKeelBarsW01
public import Cyc22SquareKeelBarsW02
public import Cyc22SquareKeelBarsW03
public import Cyc22SquareKeelBarsW04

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

theorem exact_wet_25 : exactBins (wet 25) := by
  intro t
  rcases slot_cases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem exact_wet_26 : exactBins (wet 26) := by
  intro t
  rcases slot_cases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem exact_wet_27 : exactBins (wet 27) := by
  intro t
  rcases slot_cases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem exact_wet_28 : exactBins (wet 28) := by
  intro t
  rcases slot_cases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem exact_wet_29 : exactBins (wet 29) := by
  intro t
  rcases slot_cases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem wet_exact (i : Fin 30) : complete (wet i).1.profile (wet i).2=true := by
  unfold complete
  apply decide_eq_true
  change exactBins (wet i)
  rcases wet_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exact_wet_0
  · exact exact_wet_1
  · exact exact_wet_2
  · exact exact_wet_3
  · exact exact_wet_4
  · exact exact_wet_5
  · exact exact_wet_6
  · exact exact_wet_7
  · exact exact_wet_8
  · exact exact_wet_9
  · exact exact_wet_10
  · exact exact_wet_11
  · exact exact_wet_12
  · exact exact_wet_13
  · exact exact_wet_14
  · exact exact_wet_15
  · exact exact_wet_16
  · exact exact_wet_17
  · exact exact_wet_18
  · exact exact_wet_19
  · exact exact_wet_20
  · exact exact_wet_21
  · exact exact_wet_22
  · exact exact_wet_23
  · exact exact_wet_24
  · exact exact_wet_25
  · exact exact_wet_26
  · exact exact_wet_27
  · exact exact_wet_28
  · exact exact_wet_29

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
