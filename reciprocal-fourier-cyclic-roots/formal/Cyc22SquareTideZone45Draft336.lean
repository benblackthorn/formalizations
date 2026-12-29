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

/-- Block of four-mask words starting at offset 336 for tile sizes 4 and 5. -/
@[expose] def set336 : Book :=
  {(360,1123,241,1638),
    (360,1171,241,1638),
    (360,1291,241,1638),
    (360,1543,241,1638),
    (240,241,241,1686),
    (240,361,241,1686)}

theorem pass336 : faithful 4 5 set336 := by
  intro w h
  simp only [set336,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 342 for tile sizes 4 and 5. -/
@[expose] def set342 : Book :=
  {(240,409,241,1686),
    (240,570,241,1686),
    (240,613,241,1686),
    (240,661,241,1686),
    (240,781,241,1686),
    (240,1123,241,1686)}

theorem pass342 : faithful 4 5 set342 := by
  intro w h
  simp only [set342,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 348 for tile sizes 4 and 5. -/
@[expose] def set348 : Book :=
  {(240,1171,241,1686),
    (240,1291,241,1686),
    (240,1543,241,1686),
    (360,234,241,1686),
    (360,241,241,1686),
    (360,361,241,1686)}

theorem pass348 : faithful 4 5 set348 := by
  intro w h
  simp only [set348,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 354 for tile sizes 4 and 5. -/
@[expose] def set354 : Book :=
  {(360,409,241,1686),
    (360,421,241,1686),
    (360,570,241,1686),
    (360,613,241,1686),
    (360,661,241,1686),
    (360,781,241,1686)}

theorem pass354 : faithful 4 5 set354 := by
  intro w h
  simp only [set354,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 360 for tile sizes 4 and 5. -/
@[expose] def set360 : Book :=
  {(360,1123,241,1686),
    (360,1171,241,1686),
    (360,1291,241,1686),
    (360,1543,241,1686),
    (240,1543,361,190),
    (240,1543,361,221)}

theorem pass360 : faithful 4 5 set360 := by
  intro w h
  simp only [set360,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 366 for tile sizes 4 and 5. -/
@[expose] def set366 : Book :=
  {(240,1543,361,235),
    (240,1543,361,317),
    (240,1543,361,347),
    (240,1543,361,359),
    (240,1543,361,407),
    (53,1640,361,504)}

theorem pass366 : faithful 4 5 set366 := by
  intro w h
  simp only [set366,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 372 for tile sizes 4 and 5. -/
@[expose] def set372 : Book :=
  {(240,241,361,504),
    (240,361,361,504),
    (240,409,361,504),
    (240,613,361,504),
    (240,661,361,504),
    (240,781,361,504)}

theorem pass372 : faithful 4 5 set372 := by
  intro w h
  simp only [set372,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 378 for tile sizes 4 and 5. -/
@[expose] def set378 : Book :=
  {(240,1123,361,504),
    (240,1171,361,504),
    (240,1291,361,504),
    (240,1543,361,504),
    (360,241,361,504),
    (360,361,361,504)}

theorem pass378 : faithful 4 5 set378 := by
  intro w h
  simp only [set378,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
