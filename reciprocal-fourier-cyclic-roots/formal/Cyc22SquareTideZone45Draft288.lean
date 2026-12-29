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

/-- Block of four-mask words starting at offset 288 for tile sizes 4 and 5. -/
@[expose] def set288 : Book :=
  {(360,241,241,1386),
    (360,361,241,1386),
    (360,409,241,1386),
    (360,613,241,1386),
    (360,661,241,1386),
    (360,781,241,1386)}

theorem pass288 : faithful 4 5 set288 := by
  intro w h
  simp only [set288,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 294 for tile sizes 4 and 5. -/
@[expose] def set294 : Book :=
  {(360,1123,241,1386),
    (360,1171,241,1386),
    (360,1291,241,1386),
    (360,1543,241,1386),
    (240,241,241,1434),
    (240,361,241,1434)}

theorem pass294 : faithful 4 5 set294 := by
  intro w h
  simp only [set294,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 300 for tile sizes 4 and 5. -/
@[expose] def set300 : Book :=
  {(240,409,241,1434),
    (240,613,241,1434),
    (240,661,241,1434),
    (240,781,241,1434),
    (240,1123,241,1434),
    (240,1171,241,1434)}

theorem pass300 : faithful 4 5 set300 := by
  intro w h
  simp only [set300,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 306 for tile sizes 4 and 5. -/
@[expose] def set306 : Book :=
  {(240,1291,241,1434),
    (240,1543,241,1434),
    (360,241,241,1434),
    (360,361,241,1434),
    (360,409,241,1434),
    (360,613,241,1434)}

theorem pass306 : faithful 4 5 set306 := by
  intro w h
  simp only [set306,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 312 for tile sizes 4 and 5. -/
@[expose] def set312 : Book :=
  {(360,661,241,1434),
    (360,781,241,1434),
    (360,1123,241,1434),
    (360,1171,241,1434),
    (360,1291,241,1434),
    (360,1543,241,1434)}

theorem pass312 : faithful 4 5 set312 := by
  intro w h
  simp only [set312,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 318 for tile sizes 4 and 5. -/
@[expose] def set318 : Book :=
  {(240,1543,241,1446),
    (53,1812,241,1638),
    (240,241,241,1638),
    (240,361,241,1638),
    (240,409,241,1638),
    (240,613,241,1638)}

theorem pass318 : faithful 4 5 set318 := by
  intro w h
  simp only [set318,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 324 for tile sizes 4 and 5. -/
@[expose] def set324 : Book :=
  {(240,661,241,1638),
    (240,781,241,1638),
    (240,1123,241,1638),
    (240,1171,241,1638),
    (240,1291,241,1638),
    (240,1543,241,1638)}

theorem pass324 : faithful 4 5 set324 := by
  intro w h
  simp only [set324,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 330 for tile sizes 4 and 5. -/
@[expose] def set330 : Book :=
  {(360,241,241,1638),
    (360,361,241,1638),
    (360,409,241,1638),
    (360,613,241,1638),
    (360,661,241,1638),
    (360,781,241,1638)}

theorem pass330 : faithful 4 5 set330 := by
  intro w h
  simp only [set330,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
