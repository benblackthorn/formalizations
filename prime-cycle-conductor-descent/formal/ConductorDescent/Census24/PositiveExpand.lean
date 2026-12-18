module

public import ConductorDescent.Census24.PositiveSpread

/-!
# The compact bit table has the same entries

After the first few shifts the remaining low bits of the index
still form a contiguous block. Induct on the size of that block.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

private theorem entry (k x i j : ℕ) (hk : k ≤ 18) (hi : i < 2^k)
    (hb : 2^k*j+17*i < 2^22) :
    (expand k x).testBit (2^k*j+17*i) = x.testBit (2^k*j+i) := by
  induction k generalizing x i j with
  | zero =>
    have : i = 0 := by simp only [pow_zero] at hi; omega
    subst i
    simp [expand]
  | succ k ih =>
    have hp : 0 < 2^k := by positivity
    change (expand k (step k x)).testBit _ = _
    rw [pow_succ] at hi hb ⊢
    by_cases h : i < 2^k
    · rw [Nat.mul_assoc, ih _ _ _ (by omega) h (by rwa [← Nat.mul_assoc])]
      apply step_low (by omega) (by rw [← Nat.mul_assoc]; omega)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mul_add_div hp,
        Nat.div_eq_of_lt h, Nat.add_zero, Nat.mul_mod_right]
      decide
    let l := i-2^k
    have hl : l < 2^k := by unfold l; omega
    have hd : i = 2^k+l := by unfold l; omega
    have hx : 2^k*2*j+17*i = 2^k*(2*j+17)+17*l := by rw [hd]; ring
    have hy : 2^k*2*j+i = 2^k*(2*j+1)+l := by rw [hd]; ring
    have hz : 2^k*(2*j+17)+l = 2^k*(2*j+1)+l+16*2^k := by ring
    rw [hx, hy, ih _ _ _ (by omega) hl (by rwa [← hx]), hz]
    apply step_high (by omega) (by rw [← hz]; omega)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mul_add_div hp,
      Nat.div_eq_of_lt hl, Nat.add_zero, Nat.mul_add_mod]
    decide

theorem expand_bit {i : ℕ} (hi : i < 213906) (x : ℕ) :
    (expand 18 x).testBit (17*i) = x.testBit i := by
  simpa only [zero_add, Nat.mul_zero] using entry 18 x i 0 le_rfl (by omega) (by omega)

theorem receipt_bit {x dense n a b : ℕ} (h : receipt x dense n = true) (ha : a < 462) :
    dense.testBit (address a b) = admissible x a b := by
  simp only [receipt, Bool.and_eq_true, beq_iff_eq] at h
  rw [← expand_bit (address_lt ha), h.1, admissible]

end ConductorDescent.Pentagon.Positive
