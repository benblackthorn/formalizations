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

namespace Zone34

/-- Block of four-mask words starting at offset 48 for tile sizes 3 and 4. -/
@[expose] def set48 : Book :=
  {(97,1122,240,241),
    (97,1170,240,241),
    (97,1290,240,241),
    (97,1542,240,241),
    (97,780,240,348),
    (97,240,240,361)}

theorem pass48 : faithful 3 4 set48 := by
  intro w h
  simp only [set48,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 54 for tile sizes 3 and 4. -/
@[expose] def set54 : Book :=
  {(97,360,240,361),
    (97,408,240,361),
    (97,612,240,361),
    (97,660,240,361),
    (97,780,240,361),
    (97,786,240,361)}

theorem pass54 : faithful 3 4 set54 := by
  intro w h
  simp only [set54,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 60 for tile sizes 3 and 4. -/
@[expose] def set60 : Book :=
  {(97,1122,240,361),
    (97,1170,240,361),
    (97,1290,240,361),
    (97,1542,240,361),
    (52,1290,240,409),
    (97,240,240,409)}

theorem pass60 : faithful 3 4 set60 := by
  intro w h
  simp only [set60,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 66 for tile sizes 3 and 4. -/
@[expose] def set66 : Book :=
  {(97,360,240,409),
    (97,408,240,409),
    (97,612,240,409),
    (97,660,240,409),
    (97,780,240,409),
    (97,1122,240,409)}

theorem pass66 : faithful 3 4 set66 := by
  intro w h
  simp only [set66,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 72 for tile sizes 3 and 4. -/
@[expose] def set72 : Book :=
  {(97,1170,240,409),
    (97,1290,240,409),
    (97,1542,240,409),
    (97,780,240,419),
    (97,1542,240,570),
    (97,780,240,602)}

theorem pass72 : faithful 3 4 set72 := by
  intro w h
  simp only [set72,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 78 for tile sizes 3 and 4. -/
@[expose] def set78 : Book :=
  {(97,240,240,613),
    (97,360,240,613),
    (97,408,240,613),
    (97,612,240,613),
    (97,660,240,613),
    (97,780,240,613)}

theorem pass78 : faithful 3 4 set78 := by
  intro w h
  simp only [set78,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 84 for tile sizes 3 and 4. -/
@[expose] def set84 : Book :=
  {(97,1122,240,613),
    (97,1170,240,613),
    (97,1290,240,613),
    (97,1542,240,613),
    (52,139,240,661),
    (52,450,240,661)}

theorem pass84 : faithful 3 4 set84 := by
  intro w h
  simp only [set84,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 90 for tile sizes 3 and 4. -/
@[expose] def set90 : Book :=
  {(52,705,240,661),
    (52,1290,240,661),
    (52,1545,240,661),
    (52,1856,240,661),
    (97,240,240,661),
    (97,360,240,661)}

theorem pass90 : faithful 3 4 set90 := by
  intro w h
  simp only [set90,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone34

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
