module

public import Cyc22HistoricalWeightGeometry
public import Cyc22SquareValue
public import Cyc22NativeBandMassReadback
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

namespace HistoricalWeight

open Legendre.Kary.Signed.Laurent.FourierNewton
open Cyc22.Shared93 (label)
open Cyc22.GapTwo.LocalRoute (high shared fiber)
open Cyc22.Rect (capacity)
open Cyc22.Rect.Grading (fitsBoth fits_order)
open Cyc22.Rect.Grading.Regular (losses loss_iff losses_only on_width)
open Cyc22.LengthInterface (subFourier)

/-- No transpose factor here. Both sums already retain both orders;
a rank loss of two contributes two, not one. -/
theorem at_width (q : C22ProjectiveRoot) {s : ℕ} :
    bandTotal s = Cyc22.Rect.Grading.Regular.Wt q.val s := by
  rw [NativeWeightReadback.original_band q,same_filter,losses_only]
  apply Finset.sum_congr rfl
  intro p hp
  have a := ((loss_iff q.val s p).mp hp).1
  rw [losses] at hp
  obtain ⟨hw,_⟩ := Finset.mem_filter.mp hp
  erw [loss_sites,same_rank,on_width q.val hw,a]

end HistoricalWeight

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
