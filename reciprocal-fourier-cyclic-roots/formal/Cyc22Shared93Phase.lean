module

public import RFT41C14JZeroCenter
public import Cyc22Shared93Claim

public section

open scoped BigOperators

namespace Cyc22.Shared93

noncomputable section

variable {q : ℂ}

/-- Character on the residue field induced by the twelfth power of the root. -/
@[expose] def W (q : ℂ) (x : Key) : ℂ := q ^ (12 * x.val)

open RF.T41.Fourteen.Newton.JZero renaming spin → sign

/-- Relative sign determined by a pair of layer bits. -/
@[expose] def phase (l b : Bool) : ℂ := if l then sign b else 1

theorem cut_pow {n : ℕ} (h : q ^ n = 1) (j : ℕ) :
    q ^ (j % n) = q ^ j := by
  calc
    _ = q ^ (j % n + n * (j / n)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem cyclic (hq : IsPrimitiveRoot q 22) : (q ^ 12) ^ 11 = 1 := by
  rw [← pow_mul, show 12 * 11 = 22 * 6 by rfl, pow_mul, hq.pow_eq_one, one_pow]

theorem half (hq : IsPrimitiveRoot q 22) : q ^ 11 = -1 := by
  have h : (q ^ 11 - 1) * (q ^ 11 + 1) = 0 := by
    calc
      _ = q ^ 22 - 1 := by ring
      _ = 0 := by rw [hq.pow_eq_one, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact ((by decide : ¬ ((22 : ℕ) ∣ 11)) (hq.dvd_of_pow_eq_one 11 (sub_eq_zero.mp h))).elim
  · exact eq_neg_of_add_eq_zero_left h

theorem W_zero (q : ℂ) : W q 0 = 1 := by simp [W]

theorem W_add (hq : IsPrimitiveRoot q 22) (x y : Key) : W q (x+y) = W q x * W q y := by
  unfold W
  rw [ZMod.val_add, pow_mul, cut_pow (cyclic hq), ← pow_mul, Nat.mul_add, pow_add]

theorem W_ne (hq : IsPrimitiveRoot q 22) {x : Key} (hx : x ≠ 0) : W q x ≠ 1 := by
  intro h
  have d := hq.dvd_of_pow_eq_one (12 * x.val) h
  have lt : x.val < 11 := (show Fin 11 from x).isLt
  have z : x.val = 0 := by omega
  exact hx (show (show Fin 11 from x) = (0 : Fin 11) from Fin.ext z)

private theorem cut_pair (hq : IsPrimitiveRoot q 22) (i j : ℕ) :
    q ^ (i % 22 * (j % 22)) = q ^ (i * j) := by
  rw [pow_mul, cut_pow hq.pow_eq_one i, ← pow_mul, Nat.mul_comm i (j % 22),
    pow_mul, cut_pow hq.pow_eq_one j, ← pow_mul, Nat.mul_comm j i]

theorem entry_label (hq : IsPrimitiveRoot q 22) (l b : Bool) (x t : Key) :
    entry q (label l x) (label b t) = phase l b * W q (x*t) := by
  have e : (11 * digit l + 12 * x.val) * (11 * digit b + 12 * t.val) =
      11 * (digit l * digit b) + 12 * (x.val * t.val) +
        22 * (5 * digit l * digit b + 6 * digit l * t.val +
          6 * digit b * x.val + 6 * x.val * t.val) := by ring
  unfold entry label W
  rw [ZMod.val_natCast, ZMod.val_natCast, cut_pair hq, e, pow_add, pow_mul q 22,
    hq.pow_eq_one, one_pow, mul_one, pow_add, pow_mul q 11, half hq,
    ZMod.val_mul, pow_mul q 12 ((x.val * t.val) % 11), cut_pow (cyclic hq), ← pow_mul]
  cases l <;> cases b <;> simp [digit, phase, sign]

end

end Cyc22.Shared93
