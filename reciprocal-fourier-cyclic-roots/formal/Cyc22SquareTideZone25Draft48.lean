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

namespace Zone25

/-- Block of four-mask words starting at offset 48 for tile sizes 2 and 5. -/
@[expose] def set48 : Book :=
  {(96,517,361,335),
    (96,97,361,504),
    (96,145,361,504),
    (96,265,361,504),
    (96,517,361,504),
    (96,1027,361,504)}

theorem pass48 : faithful 2 5 set48 := by
  intro w h
  simp only [set48,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 54 for tile sizes 2 and 5. -/
@[expose] def set54 : Book :=
  {(96,265,361,619),
    (96,97,361,876),
    (96,145,361,876),
    (96,265,361,876),
    (96,517,361,876),
    (96,1027,361,876)}

theorem pass54 : faithful 2 5 set54 := by
  intro w h
  simp only [set54,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 60 for tile sizes 2 and 5. -/
@[expose] def set60 : Book :=
  {(96,97,361,1386),
    (96,145,361,1386),
    (96,265,361,1386),
    (96,517,361,1386),
    (96,1027,361,1386),
    (96,145,570,63)}

theorem pass60 : faithful 2 5 set60 := by
  intro w h
  simp only [set60,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 66 for tile sizes 2 and 5. -/
@[expose] def set66 : Book :=
  {(96,145,570,123),
    (96,145,570,187),
    (96,145,570,315),
    (96,145,570,559),
    (96,7,570,571),
    (96,14,570,571)}

theorem pass66 : faithful 2 5 set66 := by
  intro w h
  simp only [set66,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 72 for tile sizes 2 and 5. -/
@[expose] def set72 : Book :=
  {(96,19,570,571),(96,21,570,571),(96,22,570,571),(96,25,570,571),(96,38,570,571),(96,42,570,571)}

theorem pass72 : faithful 2 5 set72 := by
  intro w h
  simp only [set72,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 78 for tile sizes 2 and 5. -/
@[expose] def set78 : Book :=
  {(96,44,570,571),
    (96,49,570,571),
    (96,70,570,571),
    (96,81,570,571),
    (96,131,570,571),
    (96,133,570,571)}

theorem pass78 : faithful 2 5 set78 := by
  intro w h
  simp only [set78,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 84 for tile sizes 2 and 5. -/
@[expose] def set84 : Book :=
  {(96,134,570,571),
    (96,137,570,571),
    (96,145,570,571),
    (96,146,570,571),
    (96,148,570,571),
    (96,152,570,571)}

theorem pass84 : faithful 2 5 set84 := by
  intro w h
  simp only [set84,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 90 for tile sizes 2 and 5. -/
@[expose] def set90 : Book :=
  {(96,176,570,571),
    (96,262,570,571),
    (96,265,570,571),
    (96,266,570,571),
    (96,268,570,571),
    (96,280,570,571)}

theorem pass90 : faithful 2 5 set90 := by
  intro w h
  simp only [set90,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone25

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
