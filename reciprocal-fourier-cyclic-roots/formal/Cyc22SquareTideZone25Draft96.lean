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

namespace Zone25

/-- Block of four-mask words starting at offset 96 for tile sizes 2 and 5. -/
@[expose] def set96 : Book :=
  {(96,290,570,571),
    (96,292,570,571),
    (96,296,570,571),
    (96,518,570,571),
    (96,1030,570,571),
    (96,145,570,574)}

theorem pass96 : faithful 2 5 set96 := by
  intro w h
  simp only [set96,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 102 for tile sizes 2 and 5. -/
@[expose] def set102 : Book :=
  {(96,518,570,574),(96,1030,570,574)}

theorem pass102 : faithful 2 5 set102 := by
  intro w h
  simp only [set102,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl <;> decide +kernel

end Zone25

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
