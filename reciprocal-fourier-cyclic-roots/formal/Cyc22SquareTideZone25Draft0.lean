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

/-- Block of four-mask words starting at offset 0 for tile sizes 2 and 5. -/
@[expose] def set0 : Book :=
  {(96,1027,47,317),
    (96,145,47,366),
    (96,517,47,559),
    (96,1027,47,655),
    (96,265,47,1323),
    (96,265,47,1551)}

theorem pass0 : faithful 2 5 set0 := by
  intro w h
  simp only [set0,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 6 for tile sizes 2 and 5. -/
@[expose] def set6 : Book :=
  {(96,265,220,207),
    (96,1027,220,504),
    (96,518,220,605),
    (96,1030,220,605),
    (96,518,220,606),
    (96,1030,220,606)}

theorem pass6 : faithful 2 5 set6 := by
  intro w h
  simp only [set6,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 12 for tile sizes 2 and 5. -/
@[expose] def set12 : Book :=
  {(96,388,220,636),
    (96,518,220,636),
    (96,1030,220,636),
    (96,145,220,732),
    (96,518,220,732),
    (96,1030,220,732)}

theorem pass12 : faithful 2 5 set12 := by
  intro w h
  simp only [set12,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 18 for tile sizes 2 and 5. -/
@[expose] def set18 : Book :=
  {(96,518,220,860),
    (96,1030,220,860),
    (96,1027,220,1260),
    (96,518,220,1628),
    (96,1030,220,1628),
    (96,1027,234,190)}

theorem pass18 : faithful 2 5 set18 := by
  intro w h
  simp only [set18,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 24 for tile sizes 2 and 5. -/
@[expose] def set24 : Book :=
  {(96,145,234,237),
    (96,517,234,427),
    (96,145,234,1762),
    (96,145,241,237),
    (96,517,241,243),
    (96,97,241,504)}

theorem pass24 : faithful 2 5 set24 := by
  intro w h
  simp only [set24,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 30 for tile sizes 2 and 5. -/
@[expose] def set30 : Book :=
  {(96,145,241,504),
    (96,265,241,504),
    (96,517,241,504),
    (96,1027,241,504),
    (96,97,241,756),
    (96,145,241,756)}

theorem pass30 : faithful 2 5 set30 := by
  intro w h
  simp only [set30,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 36 for tile sizes 2 and 5. -/
@[expose] def set36 : Book :=
  {(96,265,241,756),
    (96,517,241,756),
    (96,1027,241,756),
    (96,517,241,1139),
    (96,517,241,1203),
    (96,97,241,1266)}

theorem pass36 : faithful 2 5 set36 := by
  intro w h
  simp only [set36,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 42 for tile sizes 2 and 5. -/
@[expose] def set42 : Book :=
  {(96,145,241,1266),
    (96,265,241,1266),
    (96,517,241,1266),
    (96,1027,241,1266),
    (96,145,361,237),
    (96,1027,361,317)}

theorem pass42 : faithful 2 5 set42 := by
  intro w h
  simp only [set42,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone25

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
