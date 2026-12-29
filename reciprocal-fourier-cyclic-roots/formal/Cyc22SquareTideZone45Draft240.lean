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

/-- Block of four-mask words starting at offset 240 for tile sizes 4 and 5. -/
@[expose] def set240 : Book :=
  {(240,1123,241,924),
    (240,1171,241,924),
    (240,1291,241,924),
    (240,1543,241,924),
    (360,241,241,924),
    (360,361,241,924)}

theorem pass240 : faithful 4 5 set240 := by
  intro w h
  simp only [set240,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 246 for tile sizes 4 and 5. -/
@[expose] def set246 : Book :=
  {(360,409,241,924),
    (360,613,241,924),
    (360,661,241,924),
    (360,781,241,924),
    (360,1123,241,924),
    (360,1171,241,924)}

theorem pass246 : faithful 4 5 set246 := by
  intro w h
  simp only [set246,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 252 for tile sizes 4 and 5. -/
@[expose] def set252 : Book :=
  {(360,1291,241,924),
    (360,1543,241,924),
    (240,1543,241,938),
    (240,1543,241,966),
    (240,1543,241,1079),
    (240,1543,241,1103)}

theorem pass252 : faithful 4 5 set252 := by
  intro w h
  simp only [set252,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 258 for tile sizes 4 and 5. -/
@[expose] def set258 : Book :=
  {(240,241,241,1266),
    (240,361,241,1266),
    (240,409,241,1266),
    (240,613,241,1266),
    (240,661,241,1266),
    (240,781,241,1266)}

theorem pass258 : faithful 4 5 set258 := by
  intro w h
  simp only [set258,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 264 for tile sizes 4 and 5. -/
@[expose] def set264 : Book :=
  {(240,1123,241,1266),
    (240,1171,241,1266),
    (240,1291,241,1266),
    (240,1543,241,1266),
    (360,241,241,1266),
    (360,361,241,1266)}

theorem pass264 : faithful 4 5 set264 := by
  intro w h
  simp only [set264,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 270 for tile sizes 4 and 5. -/
@[expose] def set270 : Book :=
  {(360,409,241,1266),
    (360,613,241,1266),
    (360,661,241,1266),
    (360,781,241,1266),
    (360,1123,241,1266),
    (360,1171,241,1266)}

theorem pass270 : faithful 4 5 set270 := by
  intro w h
  simp only [set270,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 276 for tile sizes 4 and 5. -/
@[expose] def set276 : Book :=
  {(360,1291,241,1266),
    (360,1543,241,1266),
    (240,241,241,1386),
    (240,361,241,1386),
    (240,409,241,1386),
    (240,613,241,1386)}

theorem pass276 : faithful 4 5 set276 := by
  intro w h
  simp only [set276,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 282 for tile sizes 4 and 5. -/
@[expose] def set282 : Book :=
  {(240,661,241,1386),
    (240,781,241,1386),
    (240,1123,241,1386),
    (240,1171,241,1386),
    (240,1291,241,1386),
    (240,1543,241,1386)}

theorem pass282 : faithful 4 5 set282 := by
  intro w h
  simp only [set282,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
