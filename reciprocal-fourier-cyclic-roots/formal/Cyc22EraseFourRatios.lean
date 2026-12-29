module

public import Cyc22EraseFourPoints

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

namespace Points
variable {R : Type*} [CommRing R] (u : Points R)

theorem at_zero (i j : ℕ) : u.alt i j 0 = 0 := by
  simp [alt,bracket,cubic,jump]

theorem repeat_left (i j : ℕ) : u.alt i j i = 0 := by unfold alt bracket cubic; ring
theorem repeat_right (i j : ℕ) : u.alt i j j = 0 := by unfold alt bracket cubic; ring

theorem alt132 : u.alt 1 3 2 = -u.vand := by
  rw [← u.base]
  unfold alt bracket cubic
  ring

theorem alt231 : u.alt 2 3 1 = u.vand := by
  rw [← u.base]
  unfold alt bracket cubic
  ring

theorem alt124 : u.alt 1 2 4 = u.vand * u.sum := by
  change u.alt 1 2 (0+4) = _
  rw [u.recurrence 1 2 0]
  change u.sum*u.alt 1 2 3 - u.e2*u.alt 1 2 2 + u.e3*u.alt 1 2 1 - u.e4*u.alt 1 2 0 = _
  rw [base,repeat_right,repeat_left,at_zero]
  ring

theorem alt134 : u.alt 1 3 4 = u.vand * u.e2 := by
  change u.alt 1 3 (0+4) = _
  rw [u.recurrence 1 3 0]
  change u.sum*u.alt 1 3 3 - u.e2*u.alt 1 3 2 + u.e3*u.alt 1 3 1 - u.e4*u.alt 1 3 0 = _
  rw [repeat_right,alt132,repeat_left,at_zero]
  ring

theorem alt234 : u.alt 2 3 4 = u.vand * u.e3 := by
  change u.alt 2 3 (0+4) = _
  rw [u.recurrence 2 3 0]
  change u.sum*u.alt 2 3 3 - u.e2*u.alt 2 3 2 + u.e3*u.alt 2 3 1 - u.e4*u.alt 2 3 0 = _
  rw [repeat_right,repeat_left,alt231,at_zero]
  ring

theorem alt125 : u.alt 1 2 5 = u.vand * (u.sum^2-u.e2) := by
  change u.alt 1 2 (1+4) = _
  rw [u.recurrence 1 2 1]
  change u.sum*u.alt 1 2 4 - u.e2*u.alt 1 2 3 + u.e3*u.alt 1 2 2 - u.e4*u.alt 1 2 1 = _
  rw [alt124,base,repeat_right,repeat_left]
  ring

theorem alt135 : u.alt 1 3 5 = u.vand * (u.sum*u.e2-u.e3) := by
  change u.alt 1 3 (1+4) = _
  rw [u.recurrence 1 3 1]
  change u.sum*u.alt 1 3 4 - u.e2*u.alt 1 3 3 + u.e3*u.alt 1 3 2 - u.e4*u.alt 1 3 1 = _
  rw [alt134,repeat_right,alt132,repeat_left]
  ring

theorem alt126 : u.alt 1 2 6 = u.vand * (u.sum^3 - 2*u.sum*u.e2 + u.e3) := by
  change u.alt 1 2 (2+4) = _
  rw [u.recurrence 1 2 2]
  change u.sum*u.alt 1 2 5 - u.e2*u.alt 1 2 4 + u.e3*u.alt 1 2 3 - u.e4*u.alt 1 2 2 = _
  rw [alt125,alt124,base,repeat_right]
  ring
end Points

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
