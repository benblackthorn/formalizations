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

/-- Block of four-mask words starting at offset 0 for tile sizes 3 and 4. -/
@[expose] def set0 : Book :=
  {(52,840,46,110),(97,780,46,115),(97,780,46,248),(97,780,46,285),(52,90,46,302),(52,771,46,302)}

theorem pass0 : faithful 3 4 set0 := by
  intro w h
  simp only [set0,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 6 for tile sizes 3 and 4. -/
@[expose] def set6 : Book :=
  {(52,840,46,302),
    (52,1186,46,302),
    (97,652,46,302),
    (97,1542,46,302),
    (52,840,46,334),
    (52,840,46,358)}

theorem pass6 : faithful 3 4 set6 := by
  intro w h
  simp only [set6,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 12 for tile sizes 3 and 4. -/
@[expose] def set12 : Book :=
  {(52,840,46,362),(52,840,46,364),(97,780,46,628),(97,780,46,647),(97,780,46,818),(97,780,46,1051)}

theorem pass12 : faithful 3 4 set12 := by
  intro w h
  simp only [set12,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 18 for tile sizes 3 and 4. -/
@[expose] def set18 : Book :=
  {(97,780,46,1202),
    (97,1170,46,1222),
    (97,780,46,1418),
    (97,780,46,1610),
    (97,408,46,1804),
    (97,780,53,94)}

theorem pass18 : faithful 3 4 set18 := by
  intro w h
  simp only [set18,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 24 for tile sizes 3 and 4. -/
@[expose] def set24 : Book :=
  {(52,90,53,151),(52,771,53,151),(52,1186,53,151),(97,652,53,151),(97,1542,53,151),(97,780,53,299)}

theorem pass24 : faithful 3 4 set24 := by
  intro w h
  simp only [set24,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 30 for tile sizes 3 and 4. -/
@[expose] def set30 : Book :=
  {(97,408,53,339),
    (97,780,53,684),
    (97,780,53,775),
    (97,660,53,793),
    (97,780,53,1051),
    (97,660,53,1380)}

theorem pass30 : faithful 3 4 set30 := by
  intro w h
  simp only [set30,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 36 for tile sizes 3 and 4. -/
@[expose] def set36 : Book :=
  {(97,780,53,1425),
    (97,780,53,1617),
    (97,780,53,1712),
    (97,408,53,1825),
    (97,1170,240,55),
    (97,1170,240,122)}

theorem pass36 : faithful 3 4 set36 := by
  intro w h
  simp only [set36,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 42 for tile sizes 3 and 4. -/
@[expose] def set42 : Book :=
  {(97,240,240,241),
    (97,360,240,241),
    (97,408,240,241),
    (97,612,240,241),
    (97,660,240,241),
    (97,780,240,241)}

theorem pass42 : faithful 3 4 set42 := by
  intro w h
  simp only [set42,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone34

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
