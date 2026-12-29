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

namespace Zone24

/-- Block of four-mask words starting at offset 0 for tile sizes 2 and 4. -/
@[expose] def set0 : Book :=
  {(96,145,46,110),(96,145,46,302),(96,518,46,302),(96,1030,46,302),(96,145,46,334),(96,388,46,334)}

theorem pass0 : faithful 2 4 set0 := by
  intro w h
  simp only [set0,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 6 for tile sizes 2 and 4. -/
@[expose] def set6 : Book :=
  {(96,145,46,358),(96,145,46,362),(96,145,46,364),(96,265,46,682),(96,518,53,151),(96,1030,53,151)}

theorem pass6 : faithful 2 4 set6 := by
  intro w h
  simp only [set6,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 12 for tile sizes 2 and 4. -/
@[expose] def set12 : Book :=
  {(96,517,53,241),
    (96,1027,53,566),
    (96,1027,53,569),
    (96,262,240,234),
    (96,517,240,244),
    (96,517,240,628)}

theorem pass12 : faithful 2 4 set12 := by
  intro w h
  simp only [set12,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 18 for tile sizes 2 and 4. -/
@[expose] def set18 : Book :=
  {(96,517,240,692),(96,518,360,302),(96,1030,360,302),(96,1027,360,460)}

theorem pass18 : faithful 2 4 set18 := by
  intro w h
  simp only [set18,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

end Zone24

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
