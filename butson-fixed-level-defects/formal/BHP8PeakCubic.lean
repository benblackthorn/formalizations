module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.GroupWithZero.Basic

public section

/- Scalar peak comparison. The two available weights are 1 and 2s. -/
noncomputable section
namespace BHP8.Peak

/-- Complement of the squared half-angle sine, used as a power variable. -/
@[expose] def base (s : ℝ) := 1 - s
/-- Normalized identity-sector trace of the one-angle model. -/
@[expose] def cap (s : ℝ) := 1 - s/3
/-- Normalized identity-sector trace of the two-angle model. -/
@[expose] def pair (s t : ℝ) := 1 - (s+t)/3

variable {s t : ℝ}

theorem lower_cube (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    base s * base t ≤ pair s t ^ 3 := by
  have h : 0 ≤ (1 : ℝ)/12 - (s+t)/27 := by linarith [hs.2,ht.2]
  have a := mul_nonneg (sq_nonneg (s+t)) h
  unfold base pair
  nlinarith only [a, sq_nonneg (s-t)]

theorem two_slot {n r : ℕ} (hr : r ≤ 3*(n+1))
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    base s ^ (n+1) * base t ^ (n+1) ≤ pair s t ^ r ∧
    pair s t ^ r ≤ cap s ^ r * cap t ^ r := by
  have b : 0 ≤ base s * base t := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2)
  have z : 0 ≤ pair s t := by unfold pair; linarith [hs.2,ht.2]
  have o : pair s t ≤ 1 := by unfold pair; linarith [hs.1,ht.1]
  constructor
  · rw [← mul_pow]
    apply le_trans (pow_le_pow_left₀ b (lower_cube hs ht) (n+1))
    rw [← pow_mul]
    exact pow_le_pow_of_le_one z o hr
  · rw [← mul_pow]
    apply pow_le_pow_left₀ z
    unfold cap pair
    nlinarith only [mul_nonneg hs.1 ht.1]

theorem one_lower {n r : ℕ} (hr : r ≤ 3*(n+1)) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    base s ^ (n+1) ≤ cap s ^ r := by
  simpa only [base, pair, cap, sub_zero, add_zero, one_pow, mul_one] using
    (two_slot hr hs (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl,zero_le_one⟩)).1

private theorem tame (hs : s ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (n : ℝ) * s * cap s ^ n ≤ 3 := by
  have h0 : 0 ≤ cap s := by unfold cap; linarith [hs.2]
  have h1 : cap s ≤ 1 := by unfold cap; linarith [hs.1]
  have aux (k : ℕ) : (k : ℝ) * s * cap s ^ k ≤ 3 * (1 - cap s ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_left ih h0
      have e := mul_le_mul_of_nonneg_left
        (pow_le_one₀ h0 h1 : cap s ^ (k+1) ≤ 1) hs.1
      calc
        _ = cap s * ((k : ℝ) * s * cap s ^ k) + s * cap s ^ (k+1) := by
          rw [Nat.cast_succ, pow_succ]; ring
        _ ≤ cap s * (3 * (1 - cap s ^ k)) + s * 1 := add_le_add h e
        _ = _ := by rw [pow_succ]; unfold cap; ring
  exact (aux n).trans (by linarith only [pow_nonneg h0 n])

private theorem power_gap {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) (n : ℕ) :
    a * (a^n - b^n) ≤ (n : ℝ) * (a-b) * a^n := by
  have ha := hb.trans h
  have d := sub_nonneg.mpr h
  induction n with
  | zero => simp
  | succ n ih =>
    have z : 0 ≤ (n : ℝ) * (a-b) * a^n := by positivity
    calc
      _ = a * (a-b) * a^n + b * (a * (a^n - b^n)) := by rw [pow_succ, pow_succ]; ring
      _ ≤ a * (a-b) * a^n + a * ((n : ℝ) * (a-b) * a^n) :=
        add_le_add le_rfl ((mul_le_mul_of_nonneg_left ih hb).trans
          (mul_le_mul_of_nonneg_right h z))
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

private theorem slide {a b c : ℝ} : a ≤ b + c ↔ a-b ≤ c := by constructor <;> intro h <;> linarith

theorem upper {n r : ℕ} (hn : 0 < n) (hr : 3*n ≤ r)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    cap s ^ r ≤ base s ^ n + 36 / (n : ℝ) ∧
    2*s * cap s ^ r ≤ 2*s * base s ^ n + 216 / (n : ℝ)^2 := by
  have f0 : 0 ≤ cap s := by unfold cap; linarith [hs.2]
  have f1 : cap s ≤ 1 := by unfold cap; linarith [hs.1]
  have lt : 0 ≤ base s := sub_nonneg.mpr hs.2
  have rel : base s ≤ cap s ^ 3 := by
    simpa only [Nat.zero_add, pow_one] using one_lower (n:=0) (r:=3) le_rfl hs
  have gap : cap s ^ 3 - base s ≤ s^2 := by
    unfold cap base
    nlinarith only [sq_nonneg s, pow_nonneg hs.1 3]
  have low : (1 : ℝ)/4 ≤ cap s ^ 3 := by
    have h : (2 : ℝ)/3 ≤ cap s := by unfold cap; linarith [hs.2]
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2/3) h 3]
  have aux : cap s ^ r - base s ^ n ≤ 4 * (n : ℝ) * s^2 * (cap s ^ n)^3 := by
    have e := pow_le_pow_of_le_one f0 f1 hr
    rw [pow_mul] at e
    have e1 := mul_le_mul_of_nonneg_right low
      (sub_nonneg.mpr (pow_le_pow_left₀ lt rel n))
    have e2 := power_gap lt rel n
    have e3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
      (pow_nonneg (pow_nonneg f0 3) n)
    rw [← pow_mul (cap s) n 3, Nat.mul_comm n 3, pow_mul]
    nlinarith only [e,e1,e2,e3]
  have p : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have s0 := hs.1
  have z : 0 ≤ (n : ℝ) * s * cap s ^ n := by positivity
  have h := tame hs n
  constructor
  · rw [slide, le_div_iff₀ p]
    calc
      _ ≤ 4 * (n : ℝ) * s^2 * (cap s ^ n)^3 * n := mul_le_mul_of_nonneg_right aux p.le
      _ = 4 * ((n : ℝ) * s * cap s ^ n)^2 * cap s ^ n := by ring
      _ ≤ 4 * 3^2 * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z h 2) (by norm_num))
        (pow_le_one₀ f0 f1) (pow_nonneg f0 n) (by norm_num)
      _ = _ := by norm_num
  · rw [slide, ← mul_sub, le_div_iff₀ (pow_pos p 2)]
    calc
      _ ≤ 2*s * (4 * (n : ℝ) * s^2 * (cap s ^ n)^3) * (n : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux (by positivity))
          (sq_nonneg _)
      _ = 8 * ((n : ℝ) * s * cap s ^ n)^3 := by ring
      _ ≤ 8 * 3^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z h 3) (by norm_num)
      _ = _ := by norm_num

end BHP8.Peak
end
