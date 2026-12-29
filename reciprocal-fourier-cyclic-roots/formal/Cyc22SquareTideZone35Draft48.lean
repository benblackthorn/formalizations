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

namespace Zone35

/-- Block of four-mask words starting at offset 48 for tile sizes 3 and 5. -/
@[expose] def set48 : Book :=
  {(97,652,220,1103),
    (97,1170,220,1266),
    (97,660,220,1433),
    (97,408,220,1481),
    (52,90,220,1628),
    (52,771,220,1628)}

theorem pass48 : faithful 3 5 set48 := by
  intro w h
  simp only [set48,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 54 for tile sizes 3 and 5. -/
@[expose] def set54 : Book :=
  {(52,1186,220,1628),
    (97,652,220,1628),
    (97,1542,220,1628),
    (52,840,234,237),
    (97,1170,234,504),
    (52,329,234,655)}

theorem pass54 : faithful 3 5 set54 := by
  intro w h
  simp only [set54,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 60 for tile sizes 3 and 5. -/
@[expose] def set60 : Book :=
  {(52,1409,234,655),
    (97,652,234,655),
    (97,1170,234,1083),
    (97,1170,234,1223),
    (52,329,234,1626),
    (97,1170,234,1626)}

theorem pass60 : faithful 3 5 set60 := by
  intro w h
  simp only [set60,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 66 for tile sizes 3 and 5. -/
@[expose] def set66 : Book :=
  {(52,840,234,1762),
    (52,840,241,237),
    (52,1192,241,237),
    (97,1170,241,573),
    (97,1170,241,599),
    (52,840,361,237)}

theorem pass66 : faithful 3 5 set66 := by
  intro w h
  simp only [set66,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 72 for tile sizes 3 and 5. -/
@[expose] def set72 : Book :=
  {(97,1170,361,359),
    (97,660,361,605),
    (52,1545,361,858),
    (97,660,361,858),
    (52,840,570,63),
    (52,840,570,123)}

theorem pass72 : faithful 3 5 set72 := by
  intro w h
  simp only [set72,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 78 for tile sizes 3 and 5. -/
@[expose] def set78 : Book :=
  {(52,840,570,187),
    (52,840,570,315),
    (52,840,570,559),
    (52,1192,570,559),
    (52,23,570,571),
    (52,46,570,571)}

theorem pass78 : faithful 3 5 set78 := by
  intro w h
  simp only [set78,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 84 for tile sizes 3 and 5. -/
@[expose] def set84 : Book :=
  {(52,75,570,571),(52,77,570,571),(52,78,570,571),(52,89,570,571),(52,90,570,571),(52,92,570,571)}

theorem pass84 : faithful 3 5 set84 := by
  intro w h
  simp only [set84,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 90 for tile sizes 3 and 5. -/
@[expose] def set90 : Book :=
  {(52,102,570,571),
    (52,105,570,571),
    (52,106,570,571),
    (52,108,570,571),
    (52,120,570,571),
    (52,135,570,571)}

theorem pass90 : faithful 3 5 set90 := by
  intro w h
  simp only [set90,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone35

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
