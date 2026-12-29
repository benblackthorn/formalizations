module

public import BHP9PrintedStatement
public import BHP9ClockGauge

import BHP9PrintedPhysical
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace BHP9.Printed.Witness

open Butson.SheetMeasure.Moments (tensor)
open BHP3Rect.Numbered (defects)

/-- One height works for both real denominators on all three ordered powers.
    The rate bounds remain eventual, with their own constants. -/
theorem twelve_sixty :
    Clock.Bound H (fun _ _ => 0) ∧
    Clock.Bound (K 12) (fun _ _ => (0,0)) ∧
    Clock.Bound (K 60) (fun _ _ => (0,0)) ∧
    ∃ r : ℕ, 0 < r ∧
      0 < Clock.realDim H r ∧ 0 < (defects (tensor r H) (fun _ => 0)).1 ∧
      0 < Clock.realDim (K 12) r ∧ 0 < (defects (tensor r (K 12)) (fun _ => (0,0))).1 ∧
      0 < Clock.realDim (K 60) r ∧ 0 < (defects (tensor r (K 60)) (fun _ => (0,0))).1 := by
  have base := BHP9.Printed.physical.2.2.2 (fun _ _ => 0)
  have h12 : Clock.Bound (K 12) (fun _ _ => (0,0)) :=
    (base.2 12 (positive 12) (by decide)
      (Complex.isPrimitiveRoot_exp 12 (NeZero.ne 12))).2 (fun _ _ => (0,0))
  have h60 : Clock.Bound (K 60) (fun _ _ => (0,0)) :=
    (base.2 60 (positive 60) (by decide)
      (Complex.isPrimitiveRoot_exp 60 (NeZero.ne 60))).2 (fun _ _ => (0,0))
  refine ⟨base.1, h12, h60, ?_⟩
  obtain ⟨_, _, e⟩ := base.1
  obtain ⟨_, _, f⟩ := h12
  obtain ⟨_, _, g⟩ := h60
  obtain ⟨i, hi⟩ := Filter.eventually_atTop.mp e
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp f
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp g
  let r := max i (max j k)
  have late : max j k ≤ r := le_max_right _ _
  have x := hi r (le_max_left _ _)
  have y := hj r ((le_max_left _ _).trans late)
  have z := hk r ((le_max_right _ _).trans late)
  exact ⟨r, x.1, x.2.1, x.2.2.1, y.2.1, y.2.2.1, z.2.1, z.2.2.1⟩

end BHP9.Printed.Witness
