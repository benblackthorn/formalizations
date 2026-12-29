module

public import BHP8PeakPhase
public import BHP8OneClock

import BHP8DialPeriod
import BHP8ClockWeight

public section

/- The same group element supplies angle, tick, and the external dial.
   Multiplication uses tick addition modulo q, not a second word. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Coordinates

open Butson.SheetMeasure.Partial (T)

variable {G D : Type} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]
    {q : ℕ} [NeZero q] (c : Coordinates G D q)

/-- Represent the finite label by the corresponding power of the Fourier Berezin matrix. -/
def dialRep : G →* Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ where
  toFun g := T q (root q) ^ (c.tick g).val
  map_one' := by
    have z : c.tick (1 : G) = 0 := by
      have a := c.step 1 1
      rw [one_mul] at a
      exact add_left_cancel (a.symm.trans (add_zero _).symm)
    simp [z]
  map_mul' x y := by
    rw [c.step, Fin.val_add, dial_reduce, pow_add]

theorem dialRep_cont (i j : ZMod q × ZMod q) :
    Continuous (fun g => c.dialRep g i j) :=
  ⟨fun s _ => c.open_tick ((fun t : Fin q => (T q (root q) ^ t.val) i j) ⁻¹' s)⟩

theorem dialRep_letter {S : Set (ZMod q)ˣ} (gen : S → G)
    (ht : ∀ u : S, (c.tick (gen u)).val = (↑(u.val⁻¹) : ZMod q).val)
    (u : S) : c.dialRep (gen u) = dial u.val := by
  change T q (root q) ^ (c.tick (gen u)).val = _
  rw [ht, dial_power]

end Butson.EightMoment.PeakBridge.Coordinates
end
