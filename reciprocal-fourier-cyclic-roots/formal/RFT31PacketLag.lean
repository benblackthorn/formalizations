module

public import RFT31PacketTime
public import RFT31PacketFlat

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29

open CongruenceTorus CongruenceTorus.Indexed

variable {u t : ℂ} {p h : ℕ}

theorem lag_slots (hu : IsPrimitiveRoot u 3) (ht : t ≠ 0) (p : ℕ) (k : ZMod 26) :
    readAt u t (counts (bin p k.val) 26) = t^2 * lag (shore p u t) k := by
  rw [read_counts _ _ _ (bin_lt p k.val), unshift _ _ ht, lag, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => (j : ZMod 26)) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro i hi j hj he
    have hh := congrArg (fun a : ZMod 26 => a.val) he
    change (i : ZMod 26).val = (j : ZMod 26).val at hh
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] at hh
    exact hh
  · intro j _
    exact ⟨j.val, Finset.mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩
  · intro j hj
    have hh := bin_value hu ht p k (j : ZMod 26)
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] at hh
    exact hh

theorem full_tally (w : ℕ × ℕ) (hu : IsPrimitiveRoot u 3) (ht : t ≠ 0) (k : ZMod 26) :
    readAt u t (tally w k.val) =
      t^2 * lag (shore w.1 u t) k + t^2 * lag (shore w.2 u t) k + t^2 + t^2 := by
  unfold tally
  rw [read_add, read_add, read_add, target_slot, lag_slots hu ht, lag_slots hu ht]

theorem joint_lag {w : ℕ × ℕ} (hu : IsPrimitiveRoot u 3) (ht : t ≠ 0) (k : ZMod 26)
    (hw : checks w k.val = true) :
    lag (shore w.1 u t) k + lag (shore w.2 u t) k = -2 := by
  have hh := flat_sum hu t hw
  rw [full_tally _ hu ht k] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  linear_combination hh

theorem legal {w : ℕ × ℕ} (hu : IsPrimitiveRoot u 3) (hw : through w 25 = true)
    (ht : t ≠ 0) : mating (shore w.1 u t) (shore w.2 u t) := by
  intro k hk
  have hp : 0 < k.val := by
    by_contra! he
    apply hk
    rw [← ZMod.natCast_zmod_val k, show k.val = 0 by omega, Nat.cast_zero]
  have hh : k.val ≤ 25 := by have := k.val_lt; omega
  exact joint_lag hu ht k (passed hw hp hh)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29
