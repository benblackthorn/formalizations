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

/-- Block of four-mask words starting at offset 192 for tile sizes 3 and 4. -/
@[expose] def set192 : Book :=
  {(97,1542,360,781),
    (97,780,360,1114),
    (97,240,360,1123),
    (97,360,360,1123),
    (97,408,360,1123),
    (97,612,360,1123)}

theorem pass192 : faithful 3 4 set192 := by
  intro w h
  simp only [set192,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 198 for tile sizes 3 and 4. -/
@[expose] def set198 : Book :=
  {(97,660,360,1123),
    (97,780,360,1123),
    (97,1122,360,1123),
    (97,1170,360,1123),
    (97,1290,360,1123),
    (97,1542,360,1123)}

theorem pass198 : faithful 3 4 set198 := by
  intro w h
  simp only [set198,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 204 for tile sizes 3 and 4. -/
@[expose] def set204 : Book :=
  {(52,450,360,1291),
    (97,240,360,1291),
    (97,360,360,1291),
    (97,408,360,1291),
    (97,612,360,1291),
    (97,660,360,1291)}

theorem pass204 : faithful 3 4 set204 := by
  intro w h
  simp only [set204,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 210 for tile sizes 3 and 4. -/
@[expose] def set210 : Book :=
  {(97,780,360,1291),(97,1122,360,1291),(97,1170,360,1291),(97,1290,360,1291),(97,1542,360,1291)}

theorem pass210 : faithful 3 4 set210 := by
  intro w h
  simp only [set210,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone34

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
