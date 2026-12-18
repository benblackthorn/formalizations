module

public import ConductorDescent.Further.Range.CapacityGap
import Mathlib.Tactic.Linarith

/-!
# One shortened block

If the short block and the full blocks have different lengths, those
lengths are p and p+2. Shortening the p+2 block leaves capacity at
most p(p−1), one below the required crossing count. Shortening the
p block forces slack at least three.
-/

public section

namespace ConductorDescent.Further.Range

variable {H p q r j : ℕ}

private theorem quotient (lo : 11 ≤ p) (jp : 1 ≤ j) (small : InPrimaryRange p H)
    (lower : (j + 1) * p ≤ H) (upper : H ≤ (j + 1) * p + 2 * j) :
    H / p = j + 1 := by
  have low : j + 1 ≤ H / p := (Nat.le_div_iff_mul_le (by omega)).mpr lower
  have min : p ≤ H := by
    rw [Nat.succ_mul] at lower
    omega
  have pos := (primary_slack p H lo min small).2.1
  change 1 ≤ (p : ℤ) - 2 * (↑(H / p) : ℤ) * (↑(H / p) - 1) at pos
  have bound : 2 * j < p := by
    have step : 1 ≤ (↑(H / p) : ℤ) - 1 := by omega
    have h := mul_le_mul_of_nonneg_left step (show 0 ≤ 2 * (↑(H / p) : ℤ) by omega)
    omega
  have lt : H / p < (j + 1) + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    omega
  omega

private theorem narrow (lo : 11 ≤ p) (jp : 1 ≤ j) (small : InPrimaryRange p H)
    (eq : H = (j + 1) * p + 2) : room p H ≤ p * (p - 1) := by
  have hi := quotient lo jp small (by omega) (by omega)
  have len : p ≤ H := by rw [Nat.succ_mul] at eq; omega
  have slack := (primary_slack p H lo len small).2.1
  simp only [hi, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at slack
  have bound : 2 * j * (j + 1) ≤ p - 1 := by
    have b : 2 * (j : ℤ) * (j + 1) ≤ (p : ℤ) - 1 := by linarith only [slack]
    zify [show 1 ≤ p by omega]
    exact b
  unfold room
  rw [hi, eq, Nat.add_sub_cancel, show 2 * (j + 1) - 2 = 2 * j by omega, ← mul_assoc]
  exact (Nat.mul_le_mul_right p bound).trans_eq (mul_comm _ _)

private theorem wider (lo : 11 ≤ p) (po : Odd p) (jp : 1 ≤ j)
    (small : InPrimaryRange p H) (eq : H = (j + 1) * p + 2 * j) :
    room p H ≤ (p - 2) * (p + 1) := by
  have hi := quotient lo jp small (by omega) eq.le
  have len : p ≤ H := by rw [Nat.succ_mul] at eq; omega
  have rem : H % p = 2 * j := by
    have h := Nat.div_add_mod' H p
    rw [hi] at h
    omega
  obtain ⟨bound, slack⟩ := (primary_slack p H lo len small).2
  simp only [hi, rem, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    add_sub_cancel_right] at bound slack
  have big : 3 ≤ (p : ℤ) - 2 * (j + 1 : ℤ) * j := by
    obtain ⟨a, odd⟩ := po
    have step : 0 < (j : ℤ) := by omega
    by_contra! fail
    have twice : 2 * (j + 1 : ℤ) * j = 2 * ((j + 1 : ℤ) * j) := mul_assoc _ _ _
    have smallGap : (p : ℤ) - 2 * (j + 1 : ℤ) * j = 1 := by omega
    rw [smallGap, one_mul] at slack
    nlinarith only [slack, smallGap, step, sq_nonneg ((j : ℤ) - 1)]
  have pos : (0 : ℤ) < p := by omega
  unfold room
  rw [hi, show 2 * (j + 1) - 2 = 2 * j by omega]
  zify [show 2 ≤ H by omega, show 2 ≤ p by omega]
  have total : (H : ℤ) = (j + 1 : ℤ) * p + 2 * j := by exact_mod_cast eq
  rw [total]
  nlinarith only [mul_le_mul_of_nonneg_right big pos.le, big,
    show (1 : ℤ) ≤ j by omega]

/-- Every full cycle has the same length as the punctured cycle. -/
theorem same_punctured (lo : 11 ≤ p) (small : InPrimaryRange p H) (l : p ≤ q) (s : p ≤ r)
    (po : Odd p) (qo : Odd q) (ro : Odd r) (jp : 1 ≤ j) (eq : H = q + j * r)
    (cap : q ≠ r → (q - 2) * (r - 1) < room p H) : q = r := by
  by_contra ne
  have two : q + r ≤ H := by
    have := Nat.mul_le_mul_right r jp
    omega
  have cut := cap ne
  rcases near_lengths lo small l s po qo ro two ne cut with ⟨e, h⟩ | ⟨e, h⟩
  · subst q r
    rw [show p + 2 - 1 = p + 1 by omega] at cut
    exact cut.not_ge (wider lo po jp small (by rw [eq]; ring))
  · subst q r
    rw [Nat.add_sub_cancel] at cut
    exact cut.not_ge (narrow lo jp small (by rw [eq]; ring))


end ConductorDescent.Further.Range
