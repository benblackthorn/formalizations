module

public import ConductorDescent.Further.Bounds
import Mathlib.Tactic.Linarith

/-!
# A full block has the common length

The integral crossing bound leaves a gap of at least five below p²
as soon as two blocks occur. Even two full blocks of consecutive
odd lengths would exceed this bound.
-/

public section

namespace ConductorDescent.Further.Range

variable {H p q r j : ℕ}

/-- The aggregate number of unreserved cycles. -/
@[expose]
def room (p H : ℕ) := (2 * (H / p) - 2) * (H - 2)

theorem room_gap (lo : 11 ≤ p) (two : 2 * p ≤ H) (small : InPrimaryRange p H) :
    room p H + 4 < p ^ 2 := by
  have pos : (0 : ℤ) < p := by omega
  have big : 2 ≤ H / p := (Nat.le_div_iff_mul_le (by omega)).mpr two
  have left : 2 ≤ 2 * (H / p) := by omega
  have right : 2 ≤ H := by omega
  have part : (↑(H / p) : ℤ) * p ≤ H := by exact_mod_cast Nat.div_mul_le_self H p
  have twice : 2 * (p : ℤ) ≤ H := by exact_mod_cast two
  unfold room
  generalize H / p = b at left part ⊢
  zify [left, right]
  unfold InPrimaryRange at small
  apply lt_of_mul_lt_mul_left _ pos.le
  nlinarith only [small, twice,
    mul_le_mul_of_nonneg_right part (show 0 ≤ (H : ℤ) - 2 by omega)]

theorem gap_of_odd (a : Odd q) (b : Odd r) (ne : q ≠ r) : q + 2 ≤ r ∨ r + 2 ≤ q := by
  obtain ⟨_, _⟩ := a
  obtain ⟨_, _⟩ := b
  omega

theorem same_full (lo : 11 ≤ p) (small : InPrimaryRange p H) (l : p ≤ q) (s : p ≤ r)
    (qo : Odd q) (ro : Odd r) (two : q + r ≤ H)
    (cap : q ≠ r → (q - 1) * (r - 1) < room p H) : q = r := by
  by_contra ne
  have high := room_gap lo (by omega) small
  have cut := cap ne
  have enough : (p - 1) * (p + 1) ≤ (q - 1) * (r - 1) := by
    rcases gap_of_odd qo ro ne with lt | lt
    · exact Nat.mul_le_mul (by omega) (by omega)
    rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one] at enough
  rw [sq] at high
  omega

/-- Only the two smallest possible lengths can meet if a site is missing. -/
theorem near_lengths (lo : 11 ≤ p) (small : InPrimaryRange p H) (l : p ≤ q) (s : p ≤ r)
    (po : Odd p) (qo : Odd q) (ro : Odd r) (two : q + r ≤ H) (ne : q ≠ r)
    (cap : (q - 2) * (r - 1) < room p H) :
    (q = p ∧ r = p + 2) ∨ (q = p + 2 ∧ r = p) := by
  have high := room_gap lo (by omega) small
  have too : (p - 2) * (p + 3) ≥ p ^ 2 := by
    rw [Nat.sub_mul, Nat.mul_add, sq]
    omega
  have far : ¬(p + 4 ≤ r ∨ p + 4 ≤ q) := by
    intro alt
    have enough : (p - 2) * (p + 3) ≤ (q - 2) * (r - 1) := by
      rcases alt with e | e
      · exact Nat.mul_le_mul (by omega) (by omega)
      have e' : (p - 2) * (p + 3) ≤ (p + 2) * (p - 1) := by
        rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_add, Nat.add_mul, mul_one]
        omega
      exact e'.trans (Nat.mul_le_mul (by omega) (by omega))
    omega
  obtain ⟨_, _⟩ := po
  obtain ⟨_, _⟩ := qo
  obtain ⟨_, _⟩ := ro
  omega


end ConductorDescent.Further.Range
