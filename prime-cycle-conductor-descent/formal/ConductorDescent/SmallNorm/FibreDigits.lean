module

public import ConductorDescent.Support.NatOps
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Keeping nine residues in one integer

The nine nonidentity lags occupy separate nine-bit digits. A digit
between zero and twenty-three can be divided by five by multiplying
by thirteen and keeping the three bits after the low six. This
permits the same reduction on all nine digits at once.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Finset

variable {b n : ℕ}

/-- Digits in increasing order of place value. -/
@[expose]
def number (b : ℕ) (f : Fin n → ℕ) : ℕ := ∑ i, b ^ i.val * f i

theorem split_number (b : ℕ) (f : Fin (n + 1) → ℕ) :
    number b f = f 0 + b * number b (fun i => f i.succ) := by
  simp only [number, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
    Fin.val_succ, pow_succ', mul_assoc, mul_sum]

theorem number_add (b : ℕ) (f g : Fin n → ℕ) :
    number b f + number b g = number b (fun i => f i + g i) := by
  simp [number, mul_add, sum_add_distrib]

theorem number_sub (b : ℕ) {f g : Fin n → ℕ} (le : ∀ i, g i ≤ f i) :
    number b f - number b g = number b (fun i => f i - g i) := by
  have eq : number b f = number b (fun i => f i - g i) + number b g := by
    rw [number_add]
    simp only [Nat.sub_add_cancel (le _)]
  rw [eq, Nat.add_sub_cancel]

theorem number_mul (b c : ℕ) (f : Fin n → ℕ) :
    c * number b f = number b (fun i => c * f i) := by
  simp only [number, mul_sum, mul_left_comm c]

theorem number_lt {f : Fin n → ℕ} (low : ∀ i, f i < b) : number b f < b ^ n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    rw [split_number, pow_succ]
    have small := low 0
    have step := Nat.mul_le_mul_left b (ih (f := fun i => f i.succ) (fun i => low _))
    rw [mul_comm (b ^ n)]
    rw [Nat.mul_succ] at step
    omega

theorem read_number {f : Fin n → ℕ} (low : ∀ i, f i < b) (i : Fin n) :
    number b f / b ^ i.val % b = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have pos : 0 < b := Nat.zero_lt_of_lt (low 0)
    rw [split_number]
    cases i using Fin.cases with
    | zero => simp [Nat.mod_eq_of_lt (low 0)]
    | succ i =>
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt (low 0), zero_add]
      exact ih (fun i => low i.succ) i

theorem number_read (b x n : ℕ) : number b (fun i : Fin n => x / b ^ i.val % b) = x % b ^ n := by
  induction n generalizing x with
  | zero => simp [number, Nat.mod_one]
  | succ n ih =>
    rw [split_number, pow_succ']
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ',
      ← Nat.div_div_eq_div_mul, ih]
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd x (dvd_mul_right b (b ^ n)),
      Nat.mod_add_div]

/-- One unit in every lag position. -/
@[expose]
def units9 : ℕ := (2 ^ 81 - 1) / (2 ^ 9 - 1)

theorem units9_eq : units9 = number 512 (fun _ : Fin 9 => 1) := by decide +kernel

/-- Parallel reduction of nine small nonnegative entries. -/
@[expose]
def reduce9 (x : ℕ) :=
  dsimp% only [NatOps.sub, NatOps.mul, NatOps.shr, NatOps.band]
    x - 5 * (((13 * x) >>> 6) &&& (7 * units9))

private theorem mask (x : ℕ) (i : Fin 9) :
    (((x >>> 6) &&& (7 * units9)) / 512 ^ i.val) % 512 = (x / 512 ^ i.val % 512) / 64 := by
  have scale : (7 * units9 / 512 ^ i.val) % 512 = 7 := by
    rw [units9_eq, number_mul, read_number (fun _ => by decide)]
  rw [show 512 ^ i.val = (2 : ℕ) ^ (9 * i.val) by rw [pow_mul]; rfl,
    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib]
  change (_ &&& _) % (2 ^ 9) = _
  rw [Nat.and_mod_two_pow]
  simp only [Nat.shiftRight_eq_div_pow, pow_mul, show (2 : ℕ) ^ 9 = 512 from rfl, scale]
  rw [show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 3 ∣ 512),
    Nat.div_div_eq_div_mul, mul_comm (2 ^ 6), ← Nat.div_div_eq_div_mul]
  exact (Nat.mod_mul_right_div_self _ 64 8).symm

theorem reduce9_eq {v : Fin 9 → ℕ} (low : ∀ i, v i ≤ 23) :
    reduce9 (number 512 v) = number 512 (fun i => v i % 5) := by
  let x := 13 * number 512 v
  have div : (x >>> 6) &&& (7 * units9) = number 512 (fun i => v i / 5) := by
    have bound : ((x >>> 6) &&& (7 * units9)) < 512 ^ 9 :=
      Nat.and_le_right.trans_lt (by decide)
    rw [← Nat.mod_eq_of_lt bound, ← number_read]
    apply congrArg (number 512)
    funext i
    rw [mask]
    unfold x
    rw [number_mul, read_number (fun j => by have := low j; omega)]
    have := low i
    omega
  rw [reduce9]
  simp only [← NatOps.mul, ← NatOps.sub, ← NatOps.shr, ← NatOps.band]
  rw [div, number_mul, number_sub 512 (fun i => Nat.mul_div_le _ _)]
  simp only [← Nat.mod_eq_sub_div_mul, mul_comm 5]

end ConductorDescent.SmallNorm.Time.Ten.Fibre
