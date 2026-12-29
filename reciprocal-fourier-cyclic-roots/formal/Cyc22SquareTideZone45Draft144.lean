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

/-- Block of four-mask words starting at offset 144 for tile sizes 4 and 5. -/
@[expose] def set144 : Book :=
  {(240,1543,234,1449),
    (240,1543,234,1477),
    (240,1543,234,1596),
    (240,1543,234,1626),
    (240,1543,234,1638),
    (240,1543,234,1641)}

theorem pass144 : faithful 4 5 set144 := by
  intro w h
  simp only [set144,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 150 for tile sizes 4 and 5. -/
@[expose] def set150 : Book :=
  {(240,1543,234,1686),
    (240,1543,234,1689),
    (240,1543,234,1701),
    (240,1543,234,1731),
    (240,1543,234,1806),
    (240,1543,234,1827)}

theorem pass150 : faithful 4 5 set150 := by
  intro w h
  simp only [set150,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 156 for tile sizes 4 and 5. -/
@[expose] def set156 : Book :=
  {(240,1543,234,2000),
    (240,1543,241,190),
    (240,1543,241,221),
    (240,1543,241,235),
    (240,1543,241,317),
    (240,1543,241,347)}

theorem pass156 : faithful 4 5 set156 := by
  intro w h
  simp only [set156,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 162 for tile sizes 4 and 5. -/
@[expose] def set162 : Book :=
  {(240,1543,241,359),
    (240,1543,241,407),
    (53,1826,241,504),
    (240,241,241,504),
    (240,361,241,504),
    (240,409,241,504)}

theorem pass162 : faithful 4 5 set162 := by
  intro w h
  simp only [set162,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 168 for tile sizes 4 and 5. -/
@[expose] def set168 : Book :=
  {(240,613,241,504),
    (240,661,241,504),
    (240,781,241,504),
    (240,1123,241,504),
    (240,1171,241,504),
    (240,1291,241,504)}

theorem pass168 : faithful 4 5 set168 := by
  intro w h
  simp only [set168,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 174 for tile sizes 4 and 5. -/
@[expose] def set174 : Book :=
  {(240,1543,241,504),
    (360,241,241,504),
    (360,361,241,504),
    (360,409,241,504),
    (360,613,241,504),
    (360,661,241,504)}

theorem pass174 : faithful 4 5 set174 := by
  intro w h
  simp only [set174,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 180 for tile sizes 4 and 5. -/
@[expose] def set180 : Book :=
  {(360,781,241,504),
    (360,1123,241,504),
    (360,1171,241,504),
    (360,1291,241,504),
    (360,1543,241,504),
    (240,1543,241,571)}

theorem pass180 : faithful 4 5 set180 := by
  intro w h
  simp only [set180,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 186 for tile sizes 4 and 5. -/
@[expose] def set186 : Book :=
  {(360,661,241,571),
    (360,1171,241,571),
    (240,1543,241,599),
    (240,1543,241,655),
    (240,241,241,756),
    (240,361,241,756)}

theorem pass186 : faithful 4 5 set186 := by
  intro w h
  simp only [set186,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
