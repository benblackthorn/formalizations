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

/-- Block of four-mask words starting at offset 432 for tile sizes 4 and 5. -/
@[expose] def set432 : Book :=
  {(360,613,361,876),
    (360,661,361,876),
    (360,781,361,876),
    (360,1123,361,876),
    (360,1171,361,876),
    (360,1291,361,876)}

theorem pass432 : faithful 4 5 set432 := by
  intro w h
  simp only [set432,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 438 for tile sizes 4 and 5. -/
@[expose] def set438 : Book :=
  {(360,1543,361,876),
    (240,1543,361,882),
    (240,241,361,924),
    (240,361,361,924),
    (240,409,361,924),
    (240,613,361,924)}

theorem pass438 : faithful 4 5 set438 := by
  intro w h
  simp only [set438,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 444 for tile sizes 4 and 5. -/
@[expose] def set444 : Book :=
  {(240,661,361,924),
    (240,781,361,924),
    (240,1123,361,924),
    (240,1171,361,924),
    (240,1291,361,924),
    (240,1543,361,924)}

theorem pass444 : faithful 4 5 set444 := by
  intro w h
  simp only [set444,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 450 for tile sizes 4 and 5. -/
@[expose] def set450 : Book :=
  {(360,241,361,924),
    (360,361,361,924),
    (360,409,361,924),
    (360,613,361,924),
    (360,661,361,924),
    (360,781,361,924)}

theorem pass450 : faithful 4 5 set450 := by
  intro w h
  simp only [set450,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 456 for tile sizes 4 and 5. -/
@[expose] def set456 : Book :=
  {(360,1123,361,924),
    (360,1171,361,924),
    (360,1291,361,924),
    (360,1543,361,924),
    (240,1543,361,938),
    (240,1543,361,966)}

theorem pass456 : faithful 4 5 set456 := by
  intro w h
  simp only [set456,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 462 for tile sizes 4 and 5. -/
@[expose] def set462 : Book :=
  {(240,1543,361,1079),
    (240,1543,361,1103),
    (46,47,361,1266),
    (53,316,361,1266),
    (53,1078,361,1266),
    (240,241,361,1266)}

theorem pass462 : faithful 4 5 set462 := by
  intro w h
  simp only [set462,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 468 for tile sizes 4 and 5. -/
@[expose] def set468 : Book :=
  {(240,361,361,1266),
    (240,409,361,1266),
    (240,613,361,1266),
    (240,661,361,1266),
    (240,781,361,1266),
    (240,1123,361,1266)}

theorem pass468 : faithful 4 5 set468 := by
  intro w h
  simp only [set468,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 474 for tile sizes 4 and 5. -/
@[expose] def set474 : Book :=
  {(240,1171,361,1266),
    (240,1291,361,1266),
    (240,1543,361,1266),
    (360,241,361,1266),
    (360,361,361,1266),
    (360,409,361,1266)}

theorem pass474 : faithful 4 5 set474 := by
  intro w h
  simp only [set474,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
