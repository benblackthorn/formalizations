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

/-- Block of four-mask words starting at offset 144 for tile sizes 3 and 4. -/
@[expose] def set144 : Book :=
  {(52,1186,360,302),
    (97,652,360,302),
    (97,1542,360,302),
    (97,786,360,307),
    (52,139,360,361),
    (97,240,360,361)}

theorem pass144 : faithful 3 4 set144 := by
  intro w h
  simp only [set144,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 150 for tile sizes 3 and 4. -/
@[expose] def set150 : Book :=
  {(97,360,360,361),
    (97,408,360,361),
    (97,612,360,361),
    (97,660,360,361),
    (97,780,360,361),
    (97,1122,360,361)}

theorem pass150 : faithful 3 4 set150 := by
  intro w h
  simp only [set150,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 156 for tile sizes 3 and 4. -/
@[expose] def set156 : Book :=
  {(97,1170,360,361),
    (97,1290,360,361),
    (97,1542,360,361),
    (97,240,360,409),
    (97,360,360,409),
    (97,408,360,409)}

theorem pass156 : faithful 3 4 set156 := by
  intro w h
  simp only [set156,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 162 for tile sizes 3 and 4. -/
@[expose] def set162 : Book :=
  {(97,612,360,409),
    (97,660,360,409),
    (97,780,360,409),
    (97,786,360,409),
    (97,1122,360,409),
    (97,1170,360,409)}

theorem pass162 : faithful 3 4 set162 := by
  intro w h
  simp only [set162,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 168 for tile sizes 3 and 4. -/
@[expose] def set168 : Book :=
  {(97,1290,360,409),
    (97,1542,360,409),
    (97,1170,360,458),
    (97,1542,360,570),
    (97,660,360,590),
    (97,240,360,613)}

theorem pass168 : faithful 3 4 set168 := by
  intro w h
  simp only [set168,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 174 for tile sizes 3 and 4. -/
@[expose] def set174 : Book :=
  {(97,360,360,613),
    (97,408,360,613),
    (97,612,360,613),
    (97,660,360,613),
    (97,780,360,613),
    (97,1122,360,613)}

theorem pass174 : faithful 3 4 set174 := by
  intro w h
  simp only [set174,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 180 for tile sizes 3 and 4. -/
@[expose] def set180 : Book :=
  {(97,1170,360,613),
    (97,1290,360,613),
    (97,1542,360,613),
    (97,240,360,781),
    (97,360,360,781),
    (97,408,360,781)}

theorem pass180 : faithful 3 4 set180 := by
  intro w h
  simp only [set180,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 186 for tile sizes 3 and 4. -/
@[expose] def set186 : Book :=
  {(97,612,360,781),
    (97,660,360,781),
    (97,780,360,781),
    (97,1122,360,781),
    (97,1170,360,781),
    (97,1290,360,781)}

theorem pass186 : faithful 3 4 set186 := by
  intro w h
  simp only [set186,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone34

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
