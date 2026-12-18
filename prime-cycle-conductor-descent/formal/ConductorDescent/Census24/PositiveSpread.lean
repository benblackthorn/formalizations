module

public import ConductorDescent.Census24.PositiveCodec

/-!
# Expanding one bit of the index

A shift by sixteen times the current power of two leaves the
bit of the index at that power unchanged. Thus the two sets
of positions remain disjoint.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

variable {k i : ℕ}

theorem high_bit (hk : k ≤ 18) (hi : i < 2^22) :
    (high k).testBit i = i.testBit k := by
  have hp : 0 < 2^k := by positivity
  have hw : 0 < 2*2^k := by omega
  have hz : 2^(21-k)*(2*2^k) = (2:ℕ)^22 := by
    rw [← pow_succ', ← pow_add, show 21-k+(k+1) = 22 by omega]
  have he : (((1 <<< (2^k))-1) <<< (2^k)) < 2^(2*2^k) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, two_mul, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) (by positivity)
  rw [high, test_tile hw he (le_refl _) (by rwa [hz]), Nat.testBit_shiftLeft,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_eq_decide_div_mod_eq,
    ← Nat.mod_mul_left_div_self]
  have hm := Nat.mod_lt i hw
  have ht := (Nat.div_lt_iff_lt_mul hp).mpr hm
  rw [decide_eq_true (show i%(2*2^k)-2^k < 2^k by omega), Bool.and_true]
  have eq : i%(2*2^k)/2^k = 1 ↔ 2^k ≤ i%(2*2^k) := by
    rw [show i%(2*2^k)/2^k = 1 ↔ 1 ≤ i%(2*2^k)/2^k by omega,
      Nat.le_div_iff_mul_le hp, one_mul]
  simp only [eq, ge_iff_le]

/-- Move just those positions whose index has bit `k` set. -/
@[expose]
def step (k x : ℕ) :=
  let u := x &&& high k
  (x ^^^ u) ||| (u <<< (16*2^k))

private theorem unchanged (i k : ℕ) : (i+16*2^k).testBit k = i.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.mul_comm 16, Nat.add_mul_div_left _ _ (by positivity)]
  rw [show (i/2^k+16)%2 = i/2^k%2 by omega]

theorem step_low (hk : k ≤ 18) (hi : i < 2^22) (hb : i.testBit k = false) (x : ℕ) :
    (step k x).testBit i = x.testBit i := by
  simp only [step, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_and, high_bit hk hi, hb, Bool.and_false, Bool.xor_false]
  by_cases h : 16*2^k ≤ i
  · have he : (i-16*2^k).testBit k = false := by
      rw [← unchanged, Nat.sub_add_cancel h, hb]
    rw [high_bit hk (by omega), he]
    simp
  simp [h]

theorem step_high (hk : k ≤ 18) (hi : i+16*2^k < 2^22) (hb : i.testBit k = true)
    (x : ℕ) : (step k x).testBit (i+16*2^k) = x.testBit i := by
  simp only [step, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_and, high_bit hk hi, unchanged, hb, Nat.add_sub_cancel,
    high_bit hk (by omega : i < 2^22), decide_eq_true (Nat.le_add_left _ _)]
  simp

end ConductorDescent.Pentagon.Positive
