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

/-- Block of four-mask words starting at offset 528 for tile sizes 4 and 5. -/
@[expose] def set528 : Book :=
  {(240,1543,361,1446),
    (240,241,361,1638),
    (240,361,361,1638),
    (240,409,361,1638),
    (240,613,361,1638),
    (240,661,361,1638)}

theorem pass528 : faithful 4 5 set528 := by
  intro w h
  simp only [set528,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 534 for tile sizes 4 and 5. -/
@[expose] def set534 : Book :=
  {(240,781,361,1638),
    (240,1123,361,1638),
    (240,1171,361,1638),
    (240,1291,361,1638),
    (240,1543,361,1638),
    (360,241,361,1638)}

theorem pass534 : faithful 4 5 set534 := by
  intro w h
  simp only [set534,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 540 for tile sizes 4 and 5. -/
@[expose] def set540 : Book :=
  {(360,361,361,1638),
    (360,409,361,1638),
    (360,613,361,1638),
    (360,661,361,1638),
    (360,781,361,1638),
    (360,1123,361,1638)}

theorem pass540 : faithful 4 5 set540 := by
  intro w h
  simp only [set540,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 546 for tile sizes 4 and 5. -/
@[expose] def set546 : Book :=
  {(360,1171,361,1638),
    (360,1291,361,1638),
    (360,1543,361,1638),
    (240,241,361,1806),
    (240,361,361,1806),
    (240,409,361,1806)}

theorem pass546 : faithful 4 5 set546 := by
  intro w h
  simp only [set546,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 552 for tile sizes 4 and 5. -/
@[expose] def set552 : Book :=
  {(240,570,361,1806),
    (240,613,361,1806),
    (240,661,361,1806),
    (240,781,361,1806),
    (240,1123,361,1806),
    (240,1171,361,1806)}

theorem pass552 : faithful 4 5 set552 := by
  intro w h
  simp only [set552,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 558 for tile sizes 4 and 5. -/
@[expose] def set558 : Book :=
  {(240,1291,361,1806),
    (240,1543,361,1806),
    (360,234,361,1806),
    (360,241,361,1806),
    (360,361,361,1806),
    (360,409,361,1806)}

theorem pass558 : faithful 4 5 set558 := by
  intro w h
  simp only [set558,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 564 for tile sizes 4 and 5. -/
@[expose] def set564 : Book :=
  {(360,421,361,1806),
    (360,570,361,1806),
    (360,613,361,1806),
    (360,661,361,1806),
    (360,781,361,1806),
    (360,1123,361,1806)}

theorem pass564 : faithful 4 5 set564 := by
  intro w h
  simp only [set564,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 570 for tile sizes 4 and 5. -/
@[expose] def set570 : Book :=
  {(360,1171,361,1806),
    (360,1291,361,1806),
    (360,1543,361,1806),
    (240,1543,570,190),
    (240,1543,570,221),
    (240,1543,570,235)}

theorem pass570 : faithful 4 5 set570 := by
  intro w h
  simp only [set570,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
