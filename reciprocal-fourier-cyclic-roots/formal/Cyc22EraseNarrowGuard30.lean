module

public import Cyc22EraseNarrowDigit
public import Cyc22EraseFirstChecks

public section

/- Single ordered mark; four exact spectral supports and one integral nonzero. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow.Guard30
open scoped BigOperators Classical

/-- Narrow digit test index for case 3 with variant false. -/
abbrev ix : Index := (3,false)

theorem at0 : At ix 0 := by decide +kernel
theorem at1 : At ix 1 := by decide +kernel
theorem at2 : At ix 2 := by decide +kernel
theorem at3 : At ix 3 := by decide +kernel
theorem at4 : At ix 4 := by decide +kernel
theorem at5 : At ix 5 := by decide +kernel
theorem at6 : At ix 6 := by decide +kernel
theorem at7 : At ix 7 := by decide +kernel
theorem at8 : At ix 8 := by decide +kernel
theorem at9 : At ix 9 := by decide +kernel
theorem at10 : At ix 10 := by decide +kernel
theorem at11 : At ix 11 := by decide +kernel
theorem at12 : At ix 12 := by decide +kernel
theorem at13 : At ix 13 := by decide +kernel
theorem at14 : At ix 14 := by decide +kernel
theorem at15 : At ix 15 := by decide +kernel
theorem at16 : At ix 16 := by decide +kernel
theorem at17 : At ix 17 := by decide +kernel
theorem at18 : At ix 18 := by decide +kernel
theorem at19 : At ix 19 := by decide +kernel
theorem at20 : At ix 20 := by decide +kernel
theorem at21 : At ix 21 := by decide +kernel

theorem all_rows (i : G) : At ix i := by
  rcases First.labels i with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15
  · exact at16
  · exact at17
  · exact at18
  · exact at19
  · exact at20
  · exact at21

theorem paid : Paid ix := by decide

theorem result (q : ℂ) (hq : IsPrimitiveRoot q 22) : Radial q (A ix) (V ix) :=
  certify ix all_rows paid q hq

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow.Guard30
end
