module

public import Cyc22SquareTideReceipt

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Zone45

/-- Block of four-mask words starting at offset 720 for tile sizes 4 and 5. -/
@[expose] def set720 : Book :=
  {(360,668,570,571),
    (360,690,570,571),
    (360,692,570,571),
    (360,722,570,571),
    (360,914,570,571),
    (360,1039,570,571)}

theorem pass720 : faithful 4 5 set720 := by
  intro w h
  simp only [set720,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 726 for tile sizes 4 and 5. -/
@[expose] def set726 : Book :=
  {(360,1171,570,571),
    (360,1174,570,571),
    (360,1178,570,571),
    (360,1202,570,571),
    (240,1543,570,756),
    (360,661,570,756)}

theorem pass726 : faithful 4 5 set726 := by
  intro w h
  simp only [set726,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 732 for tile sizes 4 and 5. -/
@[expose] def set732 : Book :=
  {(360,1171,570,756),(240,1543,570,966)}

theorem pass732 : faithful 4 5 set732 := by
  intro w h
  simp only [set732,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl <;> decide +kernel

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
