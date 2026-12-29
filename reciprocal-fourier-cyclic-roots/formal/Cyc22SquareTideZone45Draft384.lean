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

/-- Block of four-mask words starting at offset 384 for tile sizes 4 and 5. -/
@[expose] def set384 : Book :=
  {(360,409,361,504),
    (360,613,361,504),
    (360,661,361,504),
    (360,781,361,504),
    (360,1123,361,504),
    (360,1171,361,504)}

theorem pass384 : faithful 4 5 set384 := by
  intro w h
  simp only [set384,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 390 for tile sizes 4 and 5. -/
@[expose] def set390 : Book :=
  {(360,1291,361,504),
    (360,1543,361,504),
    (240,1543,361,571),
    (360,661,361,571),
    (360,1171,361,571),
    (240,1543,361,599)}

theorem pass390 : faithful 4 5 set390 := by
  intro w h
  simp only [set390,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 396 for tile sizes 4 and 5. -/
@[expose] def set396 : Book :=
  {(240,1543,361,655),
    (53,1812,361,756),
    (240,241,361,756),
    (240,361,361,756),
    (240,409,361,756),
    (240,613,361,756)}

theorem pass396 : faithful 4 5 set396 := by
  intro w h
  simp only [set396,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 402 for tile sizes 4 and 5. -/
@[expose] def set402 : Book :=
  {(240,661,361,756),
    (240,781,361,756),
    (240,1123,361,756),
    (240,1171,361,756),
    (240,1291,361,756),
    (240,1543,361,756)}

theorem pass402 : faithful 4 5 set402 := by
  intro w h
  simp only [set402,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 408 for tile sizes 4 and 5. -/
@[expose] def set408 : Book :=
  {(360,241,361,756),
    (360,361,361,756),
    (360,409,361,756),
    (360,613,361,756),
    (360,661,361,756),
    (360,781,361,756)}

theorem pass408 : faithful 4 5 set408 := by
  intro w h
  simp only [set408,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 414 for tile sizes 4 and 5. -/
@[expose] def set414 : Book :=
  {(360,1123,361,756),
    (360,1171,361,756),
    (360,1291,361,756),
    (360,1543,361,756),
    (53,1826,361,876),
    (240,241,361,876)}

theorem pass414 : faithful 4 5 set414 := by
  intro w h
  simp only [set414,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 420 for tile sizes 4 and 5. -/
@[expose] def set420 : Book :=
  {(240,361,361,876),
    (240,409,361,876),
    (240,613,361,876),
    (240,661,361,876),
    (240,781,361,876),
    (240,1123,361,876)}

theorem pass420 : faithful 4 5 set420 := by
  intro w h
  simp only [set420,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 426 for tile sizes 4 and 5. -/
@[expose] def set426 : Book :=
  {(240,1171,361,876),
    (240,1291,361,876),
    (240,1543,361,876),
    (360,241,361,876),
    (360,361,361,876),
    (360,409,361,876)}

theorem pass426 : faithful 4 5 set426 := by
  intro w h
  simp only [set426,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
