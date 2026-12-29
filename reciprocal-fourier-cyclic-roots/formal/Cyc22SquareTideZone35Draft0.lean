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

/-- Block of four-mask words starting at offset 0 for tile sizes 3 and 5. -/
@[expose] def set0 : Book :=
  {(52,588,47,190),
    (52,1409,47,190),
    (97,147,47,190),
    (97,652,47,190),
    (97,1043,47,190),
    (97,1170,47,190)}

theorem pass0 : faithful 3 5 set0 := by
  intro w h
  simp only [set0,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 6 for tile sizes 3 and 5. -/
@[expose] def set6 : Book :=
  {(52,329,47,347),
    (97,1170,47,347),
    (52,840,47,366),
    (97,408,47,606),
    (97,1170,47,1117),
    (97,660,47,1141)}

theorem pass6 : faithful 3 5 set6 := by
  intro w h
  simp only [set6,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 12 for tile sizes 3 and 5. -/
@[expose] def set12 : Book :=
  {(52,1545,47,1799),
    (97,660,47,1799),
    (97,660,220,343),
    (52,90,220,605),
    (52,771,220,605),
    (52,1186,220,605)}

theorem pass12 : faithful 3 5 set12 := by
  intro w h
  simp only [set12,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 18 for tile sizes 3 and 5. -/
@[expose] def set18 : Book :=
  {(97,652,220,605),
    (97,1542,220,605),
    (52,90,220,606),
    (52,771,220,606),
    (52,1186,220,606),
    (97,652,220,606)}

theorem pass18 : faithful 3 5 set18 := by
  intro w h
  simp only [set18,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 24 for tile sizes 3 and 5. -/
@[expose] def set24 : Book :=
  {(97,1542,220,606),
    (52,90,220,636),
    (52,771,220,636),
    (52,1186,220,636),
    (97,652,220,636),
    (97,1542,220,636)}

theorem pass24 : faithful 3 5 set24 := by
  intro w h
  simp only [set24,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 30 for tile sizes 3 and 5. -/
@[expose] def set30 : Book :=
  {(52,90,220,732),
    (52,771,220,732),
    (52,840,220,732),
    (52,1186,220,732),
    (97,652,220,732),
    (97,1542,220,732)}

theorem pass30 : faithful 3 5 set30 := by
  intro w h
  simp only [set30,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 36 for tile sizes 3 and 5. -/
@[expose] def set36 : Book :=
  {(52,90,220,860),
    (52,771,220,860),
    (52,1186,220,860),
    (97,652,220,860),
    (97,1542,220,860),
    (52,643,220,1103)}

theorem pass36 : faithful 3 5 set36 := by
  intro w h
  simp only [set36,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Block of four-mask words starting at offset 42 for tile sizes 3 and 5. -/
@[expose] def set42 : Book :=
  {(52,778,220,1103),
    (52,1409,220,1103),
    (97,142,220,1103),
    (97,526,220,1103),
    (97,646,220,1103),
    (97,650,220,1103)}

theorem pass42 : faithful 3 5 set42 := by
  intro w h
  simp only [set42,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zone35

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
