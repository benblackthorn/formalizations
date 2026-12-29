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

/-- Block of four-mask words starting at offset 192 for tile sizes 3 and 5. -/
@[expose] def set192 : Book :=
  {(97,452,570,571),
    (97,538,570,571),
    (97,554,570,571),
    (97,562,570,571),
    (97,652,570,571),
    (97,1066,570,571)}

theorem pass192 : faithful 3 5 set192 := by
  intro w h
  simp only [set192,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 198 for tile sizes 3 and 5. -/
@[expose] def set198 : Book :=
  {(97,1106,570,571),
    (97,1162,570,571),
    (97,1542,570,571),
    (52,90,570,574),
    (52,771,570,574),
    (52,840,570,574)}

theorem pass198 : faithful 3 5 set198 := by
  intro w h
  simp only [set198,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 204 for tile sizes 3 and 5. -/
@[expose] def set204 : Book :=
  {(52,1186,570,574),(97,652,570,574),(97,1542,570,574)}

theorem pass204 : faithful 3 5 set204 := by
  intro w h
  simp only [set204,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> decide +kernel

end Zone35

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
