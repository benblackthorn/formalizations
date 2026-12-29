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

/-- Block of four-mask words starting at offset 48 for tile sizes 4 and 5. -/
@[expose] def set48 : Book :=
  {(240,1543,47,1701),
    (240,1543,47,1731),
    (240,1543,47,1806),
    (240,1543,47,1813),
    (240,1543,47,1827),
    (240,1543,220,190)}

theorem pass48 : faithful 4 5 set48 := by
  intro w h
  simp only [set48,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 54 for tile sizes 4 and 5. -/
@[expose] def set54 : Book :=
  {(240,1543,220,221),
    (240,1543,220,235),
    (240,1543,220,317),
    (240,1543,220,347),
    (240,1543,220,359),
    (240,1543,220,407)}

theorem pass54 : faithful 4 5 set54 := by
  intro w h
  simp only [set54,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 60 for tile sizes 4 and 5. -/
@[expose] def set60 : Book :=
  {(240,1543,220,504),
    (240,1543,220,571),
    (240,1543,220,599),
    (240,1543,220,655),
    (240,1543,220,756),
    (240,1543,220,876)}

theorem pass60 : faithful 4 5 set60 := by
  intro w h
  simp only [set60,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 66 for tile sizes 4 and 5. -/
@[expose] def set66 : Book :=
  {(240,1543,220,882),
    (240,1543,220,924),
    (240,1543,220,938),
    (240,1543,220,945),
    (240,1543,220,966),
    (240,1543,220,969)}

theorem pass66 : faithful 4 5 set66 := by
  intro w h
  simp only [set66,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 72 for tile sizes 4 and 5. -/
@[expose] def set72 : Book :=
  {(240,1543,220,1079),
    (46,707,220,1103),
    (46,709,220,1103),
    (46,713,220,1103),
    (46,721,220,1103),
    (46,737,220,1103)}

theorem pass72 : faithful 4 5 set72 := by
  intro w h
  simp only [set72,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 78 for tile sizes 4 and 5. -/
@[expose] def set78 : Book :=
  {(46,880,220,1103),
    (46,961,220,1103),
    (46,1349,220,1103),
    (46,1729,220,1103),
    (53,1384,220,1103),
    (53,1698,220,1103)}

theorem pass78 : faithful 4 5 set78 := by
  intro w h
  simp only [set78,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 84 for tile sizes 4 and 5. -/
@[expose] def set84 : Book :=
  {(240,899,220,1103),
    (240,1543,220,1103),
    (240,1550,220,1103),
    (240,1558,220,1103),
    (240,1574,220,1103),
    (240,1543,220,1260)}

theorem pass84 : faithful 4 5 set84 := by
  intro w h
  simp only [set84,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 90 for tile sizes 4 and 5. -/
@[expose] def set90 : Book :=
  {(240,1543,220,1266),
    (240,1543,220,1372),
    (240,1543,220,1386),
    (240,1543,220,1393),
    (240,1543,220,1434),
    (240,1543,220,1446)}

theorem pass90 : faithful 4 5 set90 := by
  intro w h
  simp only [set90,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
