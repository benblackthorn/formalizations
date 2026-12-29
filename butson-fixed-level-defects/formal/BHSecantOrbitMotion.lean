module

public import BHSecantOrbitBase

/-! Normalize a nonzero first frequency h using the block index h z. The
ordinary coordinate d then records the point c + z d on a line. -/

public section

namespace Butson.Secant.Orbit

open DirectionLaw DirectionLaw.Modes

variable {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p))

/-- The normalized mode with nonzero first frequency h. -/
@[expose] def vertex (h : (ZMod p)ˣ) (c z d : ZMod p) : State p :=
  (c + z * d, h.val * z, h.val, d)

/-- Modes at zero first frequency stay in the same block and keep d. -/
theorem zero_step (F : Family p) (u : (ZMod p)ˣ) (t l d : ZMod p) :
    step F u (t, l, 0, d) = (sendT F u t l d, l, 0, d) := by
  simp only [step, sendD, sendL, sendT, mul_zero, sub_zero, Equiv.apply_symm_apply,
    sub_sub_cancel, ← mul_assoc, u.val_inv, one_mul]

private theorem ordinary (h : (ZMod p)ˣ) {z : ZMod p} (hz : z ≠ 0) :
    blocks π (h.val * z) = 1 :=
  ite_eq_right (mul_ne_zero h.ne_zero hz)

private theorem block_shift (h u : (ZMod p)ˣ) (z : ZMod p) :
    sendL u (h.val * z) h.val = h.val * (z - u.inv) := by
  rw [sendL, mul_sub, mul_comm u.inv]

private theorem row_shift (h u : (ZMod p)ˣ) (c d : ZMod p) {z : ZMod p} (hz : z ≠ 0) :
    sendT (blocks π) u (c + z * d) (h.val * z) d = c + (z - u.inv) * d := by
  rw [sendT, ordinary π h hz, sub_mul, ← add_sub_assoc]
  rfl

/-- Away from block zero, a permitted step translates z and keeps d. -/
theorem ordinary_step (h u : (ZMod p)ˣ) (c d : ZMod p) {z : ZMod p} (hz : z ≠ 0)
    (he : z ≠ u.inv) :
    step (blocks π) u (vertex h c z d) = vertex h c (z - u.inv) d := by
  simp only [vertex, step, sendD, row_shift π h u c d hz, block_shift,
    ordinary π h (sub_ne_zero.mpr he), Equiv.Perm.one_apply]
  rw [add_sub_add_left_eq_sub, sub_mul, sub_sub_cancel, ← mul_assoc, u.val_inv, one_mul]

/-- At z equal to the shift, the arrival uses the exceptional permutation. -/
theorem enter_step (h u : (ZMod p)ˣ) (c d : ZMod p) :
    step (blocks π) u (vertex h c u.inv d) = vertex h c 0 (entrance π c u d) := by
  have hu : u.inv ≠ 0 := u⁻¹.ne_zero
  simp only [vertex, step, sendD, row_shift π h u c d hu, block_shift, sub_self,
    mul_zero, zero_mul, add_zero, entrance, blocks, ite_true]

/-- Starting in block zero determines the second frequency at departure. -/
theorem leave_step (h u : (ZMod p)ˣ) (c n : ZMod p) :
    step (blocks π) u (vertex h c 0 n) = vertex h c (-u.inv) (leave π c u n) := by
  have hu : -u.inv ≠ 0 := neg_ne_zero.mpr u⁻¹.ne_zero
  have e : sendT (blocks π) u c 0 n = π.symm (π c - u.inv * n) := by
    simp only [sendT, blocks, ite_true]
  have a : sendL u 0 h.val = h.val * -u.inv := by
    simpa only [mul_zero, zero_sub] using block_shift h u 0
  simp only [vertex, step, sendD, zero_mul, add_zero, mul_zero, e, a, ordinary π h hu,
    Equiv.Perm.one_apply, leave, neg_mul, ← mul_assoc, u.inv_val, one_mul, ← sub_eq_add_neg,
    sub_sub_cancel]

/-- Reversing the twist interchanges entrance with the inverse departure. -/
theorem leave_entrance (c : ZMod p) (u : (ZMod p)ˣ) (d : ZMod p) :
    leave π c u (entrance π c (-u) d) = d := by
  have e : (-u).inv = -u.inv := rfl
  rw [leave, entrance, e, Units.val_neg, neg_mul, neg_mul, ← mul_neg, ← mul_assoc,
    u.inv_val, one_mul, sub_neg_eq_add, add_sub_cancel, π.symm_apply_apply,
    ← sub_eq_add_neg, sub_sub_cancel, ← mul_assoc, u.val_inv, one_mul]

end Butson.Secant.Orbit
