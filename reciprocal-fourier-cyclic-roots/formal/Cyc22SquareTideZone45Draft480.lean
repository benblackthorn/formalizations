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

/-- Block of four-mask words starting at offset 480 for tile sizes 4 and 5. -/
@[expose] def set480 : Book :=
  {(360,613,361,1266),
    (360,661,361,1266),
    (360,781,361,1266),
    (360,1123,361,1266),
    (360,1171,361,1266),
    (360,1291,361,1266)}

theorem pass480 : faithful 4 5 set480 := by
  intro w h
  simp only [set480,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 486 for tile sizes 4 and 5. -/
@[expose] def set486 : Book :=
  {(360,1543,361,1266),
    (53,1640,361,1386),
    (240,241,361,1386),
    (240,361,361,1386),
    (240,409,361,1386),
    (240,613,361,1386)}

theorem pass486 : faithful 4 5 set486 := by
  intro w h
  simp only [set486,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 492 for tile sizes 4 and 5. -/
@[expose] def set492 : Book :=
  {(240,661,361,1386),
    (240,781,361,1386),
    (240,1123,361,1386),
    (240,1171,361,1386),
    (240,1291,361,1386),
    (240,1543,361,1386)}

theorem pass492 : faithful 4 5 set492 := by
  intro w h
  simp only [set492,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 498 for tile sizes 4 and 5. -/
@[expose] def set498 : Book :=
  {(360,241,361,1386),
    (360,361,361,1386),
    (360,409,361,1386),
    (360,613,361,1386),
    (360,661,361,1386),
    (360,781,361,1386)}

theorem pass498 : faithful 4 5 set498 := by
  intro w h
  simp only [set498,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 504 for tile sizes 4 and 5. -/
@[expose] def set504 : Book :=
  {(360,1123,361,1386),
    (360,1171,361,1386),
    (360,1291,361,1386),
    (360,1543,361,1386),
    (240,241,361,1434),
    (240,361,361,1434)}

theorem pass504 : faithful 4 5 set504 := by
  intro w h
  simp only [set504,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 510 for tile sizes 4 and 5. -/
@[expose] def set510 : Book :=
  {(240,409,361,1434),
    (240,613,361,1434),
    (240,661,361,1434),
    (240,781,361,1434),
    (240,1123,361,1434),
    (240,1171,361,1434)}

theorem pass510 : faithful 4 5 set510 := by
  intro w h
  simp only [set510,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 516 for tile sizes 4 and 5. -/
@[expose] def set516 : Book :=
  {(240,1291,361,1434),
    (240,1543,361,1434),
    (360,241,361,1434),
    (360,361,361,1434),
    (360,409,361,1434),
    (360,613,361,1434)}

theorem pass516 : faithful 4 5 set516 := by
  intro w h
  simp only [set516,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 522 for tile sizes 4 and 5. -/
@[expose] def set522 : Book :=
  {(360,661,361,1434),
    (360,781,361,1434),
    (360,1123,361,1434),
    (360,1171,361,1434),
    (360,1291,361,1434),
    (360,1543,361,1434)}

theorem pass522 : faithful 4 5 set522 := by
  intro w h
  simp only [set522,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
