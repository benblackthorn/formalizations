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

namespace Zone23

/-- Block of four-mask words starting at offset 0 for tile sizes 2 and 3. -/
@[expose] def set0 : Book :=
  {(96,1027,52,30),
    (96,1027,52,556),
    (96,1027,52,1200),
    (96,1027,97,75),
    (96,97,97,240),
    (96,145,97,240)}

theorem pass0 : faithful 2 3 set0 := by
  intro w h
  simp only [set0,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 6 for tile sizes 2 and 3. -/
@[expose] def set6 : Book :=
  {(96,265,97,240),(96,517,97,240),(96,1027,97,240),(96,145,97,325),(96,97,97,360),(96,145,97,360)}

theorem pass6 : faithful 2 3 set6 := by
  intro w h
  simp only [set6,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 12 for tile sizes 2 and 3. -/
@[expose] def set12 : Book :=
  {(96,265,97,360),(96,517,97,360),(96,1027,97,360),(96,97,97,612),(96,138,97,612),(96,145,97,612)}

theorem pass12 : faithful 2 3 set12 := by
  intro w h
  simp only [set12,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 18 for tile sizes 2 and 3. -/
@[expose] def set18 : Book :=
  {(96,262,97,612),
    (96,265,97,612),
    (96,517,97,612),
    (96,1027,97,612),
    (96,97,97,1122),
    (96,145,97,1122)}

theorem pass18 : faithful 2 3 set18 := by
  intro w h
  simp only [set18,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 24 for tile sizes 2 and 3. -/
@[expose] def set24 : Book :=
  {(96,265,97,1122),(96,517,97,1122),(96,1027,97,1122)}

theorem pass24 : faithful 2 3 set24 := by
  intro w h
  simp only [set24,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> decide +kernel

end Zone23

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
