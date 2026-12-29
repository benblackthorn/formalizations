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

/-- Block of four-mask words starting at offset 192 for tile sizes 4 and 5. -/
@[expose] def set192 : Book :=
  {(240,409,241,756),
    (240,613,241,756),
    (240,661,241,756),
    (240,781,241,756),
    (240,1123,241,756),
    (240,1171,241,756)}

theorem pass192 : faithful 4 5 set192 := by
  intro w h
  simp only [set192,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 198 for tile sizes 4 and 5. -/
@[expose] def set198 : Book :=
  {(240,1291,241,756),
    (240,1543,241,756),
    (360,241,241,756),
    (360,361,241,756),
    (360,409,241,756),
    (360,613,241,756)}

theorem pass198 : faithful 4 5 set198 := by
  intro w h
  simp only [set198,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 204 for tile sizes 4 and 5. -/
@[expose] def set204 : Book :=
  {(360,661,241,756),
    (360,781,241,756),
    (360,1123,241,756),
    (360,1171,241,756),
    (360,1291,241,756),
    (360,1543,241,756)}

theorem pass204 : faithful 4 5 set204 := by
  intro w h
  simp only [set204,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 210 for tile sizes 4 and 5. -/
@[expose] def set210 : Book :=
  {(240,241,241,876),
    (240,361,241,876),
    (240,409,241,876),
    (240,613,241,876),
    (240,661,241,876),
    (240,781,241,876)}

theorem pass210 : faithful 4 5 set210 := by
  intro w h
  simp only [set210,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 216 for tile sizes 4 and 5. -/
@[expose] def set216 : Book :=
  {(240,1123,241,876),
    (240,1171,241,876),
    (240,1291,241,876),
    (240,1543,241,876),
    (360,241,241,876),
    (360,361,241,876)}

theorem pass216 : faithful 4 5 set216 := by
  intro w h
  simp only [set216,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 222 for tile sizes 4 and 5. -/
@[expose] def set222 : Book :=
  {(360,409,241,876),
    (360,613,241,876),
    (360,661,241,876),
    (360,781,241,876),
    (360,1123,241,876),
    (360,1171,241,876)}

theorem pass222 : faithful 4 5 set222 := by
  intro w h
  simp only [set222,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 228 for tile sizes 4 and 5. -/
@[expose] def set228 : Book :=
  {(360,1291,241,876),
    (360,1543,241,876),
    (240,1543,241,882),
    (46,47,241,924),
    (53,316,241,924),
    (53,1078,241,924)}

theorem pass228 : faithful 4 5 set228 := by
  intro w h
  simp only [set228,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 234 for tile sizes 4 and 5. -/
@[expose] def set234 : Book :=
  {(240,241,241,924),
    (240,361,241,924),
    (240,409,241,924),
    (240,613,241,924),
    (240,661,241,924),
    (240,781,241,924)}

theorem pass234 : faithful 4 5 set234 := by
  intro w h
  simp only [set234,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
