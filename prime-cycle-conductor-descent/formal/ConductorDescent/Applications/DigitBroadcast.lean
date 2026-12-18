module

public import ConductorDescent.Applications.DigitReduce
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# Repeating one field across a row

The geometric sum with ratio two to the field width copies
the low field into every position, without carries.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Tile n consecutive copies of the low w bits. -/
@[expose]
def repeatBits (w n x : ℕ) : ℕ := (x &&& mask w) * (mask (w * n) / mask w)

/-- Repeat the low field in every column. -/
@[expose]
def broadcast (w n : ℕ) (x : Lanes) : Lanes :=
  ⟨repeatBits w n x.nz, repeatBits w n x.two, repeatBits w n x.neg⟩

variable {w n j p : ℕ}

private theorem expand (hw : 0 < w) (x n : ℕ) :
    repeatBits w n x = x % 2 ^ w * ∑ i ∈ Finset.range n, (2 ^ w) ^ i := by
  have hp : 1 < 2 ^ w := Nat.one_lt_pow hw.ne' (by decide)
  rw [repeatBits, mask, mask, Nat.pow_mul, Nat.geomSum_eq hp, Nat.and_two_pow_sub_one_eq_mod]

private theorem step (hw : 0 < w) (x n : ℕ) :
    repeatBits w (n + 1) x = 2 ^ w * repeatBits w n x + x % 2 ^ w := by
  rw [expand hw, expand hw, Finset.sum_range_succ']
  simp only [Nat.pow_succ', ← Finset.mul_sum, Nat.pow_zero, Nat.mul_add, Nat.mul_one,
    Nat.mul_left_comm (x % (2 ^ w)) (2 ^ w)]

theorem repeat_bit (hp : p < w) (hj : j < n) (x : ℕ) :
    (repeatBits w n x).testBit (j * w + p) = x.testBit p := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [step (by omega), Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
    cases j with
    | zero => simp [hp]
    | succ j =>
      rw [Nat.succ_mul, ite_eq_right (by omega),
        show j * w + w + p - w = j * w + p by omega]
      exact ih (by omega)

theorem coeff_broadcast (hp : p < w) (hj : j < n) (x : Lanes) :
    coeff w p j (broadcast w n x) = x.atBit p := by
  simp only [coeff, broadcast, Lanes.atBit, repeat_bit hp hj]

end ConductorDescent.DigitCheck
