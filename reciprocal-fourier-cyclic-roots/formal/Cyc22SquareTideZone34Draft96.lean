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

/-- Block of four-mask words starting at offset 96 for tile sizes 3 and 4. -/
@[expose] def set96 : Book :=
  {(97,408,240,661),
    (97,612,240,661),
    (97,660,240,661),
    (97,780,240,661),
    (97,786,240,661),
    (97,1122,240,661)}

theorem pass96 : faithful 3 4 set96 := by
  intro w h
  simp only [set96,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 102 for tile sizes 3 and 4. -/
@[expose] def set102 : Book :=
  {(97,1170,240,661),
    (97,1290,240,661),
    (97,1542,240,661),
    (97,408,240,678),
    (97,780,240,962),
    (52,1856,240,1123)}

theorem pass102 : faithful 3 4 set102 := by
  intro w h
  simp only [set102,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 108 for tile sizes 3 and 4. -/
@[expose] def set108 : Book :=
  {(97,240,240,1123),
    (97,360,240,1123),
    (97,408,240,1123),
    (97,612,240,1123),
    (97,660,240,1123),
    (97,780,240,1123)}

theorem pass108 : faithful 3 4 set108 := by
  intro w h
  simp only [set108,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 114 for tile sizes 3 and 4. -/
@[expose] def set114 : Book :=
  {(97,1122,240,1123),
    (97,1170,240,1123),
    (97,1290,240,1123),
    (97,1542,240,1123),
    (52,1290,240,1171),
    (97,240,240,1171)}

theorem pass114 : faithful 3 4 set114 := by
  intro w h
  simp only [set114,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 120 for tile sizes 3 and 4. -/
@[expose] def set120 : Book :=
  {(97,360,240,1171),
    (97,408,240,1171),
    (97,612,240,1171),
    (97,660,240,1171),
    (97,780,240,1171),
    (97,1122,240,1171)}

theorem pass120 : faithful 3 4 set120 := by
  intro w h
  simp only [set120,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 126 for tile sizes 3 and 4. -/
@[expose] def set126 : Book :=
  {(97,1170,240,1171),
    (97,1290,240,1171),
    (97,1542,240,1171),
    (97,1290,240,1194),
    (97,780,360,61),
    (52,46,360,241)}

theorem pass126 : faithful 3 4 set126 := by
  intro w h
  simp only [set126,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 132 for tile sizes 3 and 4. -/
@[expose] def set132 : Book :=
  {(97,240,360,241),
    (97,360,360,241),
    (97,408,360,241),
    (97,612,360,241),
    (97,660,360,241),
    (97,780,360,241)}

theorem pass132 : faithful 3 4 set132 := by
  intro w h
  simp only [set132,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 138 for tile sizes 3 and 4. -/
@[expose] def set138 : Book :=
  {(97,1122,360,241),
    (97,1170,360,241),
    (97,1290,360,241),
    (97,1542,360,241),
    (52,90,360,302),
    (52,771,360,302)}

theorem pass138 : faithful 3 4 set138 := by
  intro w h
  simp only [set138,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone34

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
