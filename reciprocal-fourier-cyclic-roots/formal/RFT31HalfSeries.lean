module

public import RFT31HalfRead
public import RFT31HalfAll

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t ω : ℂ} {i : Fin 29} {b : Bool} {p m r : ℕ}

/-- The +2 shift is attached to the true signed lag, not to the raised chart. -/
theorem half_series (hu : IsPrimitiveRoot u 3) (ht : t ≠ 0) (p : ℕ) :
    (∑ j : ZMod 5, t^j.val * slots p u j) = t^2 * lag (shore p u t) 13 := by
  have hs := lag_slots hu ht p (13 : ZMod 26)
  rw [show (13 : ZMod 26).val = 13 by decide] at hs
  rw [← hs, ← group_sum hu p t]
  symm
  refine Finset.sum_bij (fun j _ => (j : ZMod 5)) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro j hj k hk he
    have hv := congrArg (fun z : ZMod 5 => z.val) he
    change (j : ZMod 5).val = (k : ZMod 5).val at hv
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)] at hv
    exact hv
  · intro j _
    exact ⟨j.val, Finset.mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩
  · intro j hj
    rw [slots, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]

theorem table_entries (i : Fin 29) (b : Bool) (hu : IsPrimitiveRoot u 3) :
    slots (word i b) u 2 = -1 ∧
    (slots (word i b) u 1)^3 + (slots (word i b) u 3)^3 = 0 :=
  mid_cube hu (guards i b)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
