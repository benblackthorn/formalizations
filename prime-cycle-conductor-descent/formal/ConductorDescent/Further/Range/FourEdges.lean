module

public import ConductorDescent.Further.Range.PositiveSize

/-!
# Every singleton product is needed

If j cycles of the second length q occur, the residue of jq is
four. Their combined deficit from the fixed set is at most four.
Together the two counts force equality.
-/

public section

namespace ConductorDescent.Further.Range

variable {H p q r j h : ℕ}

theorem residue {i : ℕ} (lo : 11 ≤ r)
    (size : 2 * (h * r + 2) = i * r + j * q) : (j * q) % r = 4 := by
  rw [Nat.mul_add, ← Nat.mul_assoc] at size
  have eq := congrArg (· % r) size
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (by omega : 2 * 2 < r)] at eq
  exact eq.symm

theorem must_be_least {m : ℕ} (lo : 11 ≤ p) (pr : p ≤ r) (pq : p ≤ q)
    (po : Odd p) (ro : Odd r) (small : InPrimaryRange p (h * r + 2))
    (bound : m ≤ 2 * pairs h + 1) (pos : 0 < j) (rem : j * q % r = 4)
    (cost : j * (q - m) ≤ 4) : r = p := by
  by_contra ne
  obtain ⟨a, ap⟩ := po
  obtain ⟨b, br⟩ := ro
  have wide := spare lo small (show p + 2 ≤ r by omega)
  have cap := (Nat.le_mul_of_pos_left (q - m) pos).trans cost
  have single := (Nat.mul_le_mul_left j (show 4 ≤ q - m by omega)).trans cost
  rw [show j = 1 by omega, one_mul, Nat.mod_eq_of_lt (by omega : q < r)] at rem
  omega

theorem four_needed {m : ℕ} (lo : 11 ≤ p) (pq : p < q)
    (le : m ≤ p) (pos : 0 < j) (rem : j * q % p = 4)
    (cost : j * (q - m) ≤ 4) :
    m = p ∧ j * (q - p) = 4 ∧ q ≤ p + 4 := by
  have cap := (Nat.mul_le_mul_left j (show q - p ≤ q - m by omega)).trans cost
  have small := (Nat.le_mul_of_pos_left (q - p) pos).trans cap
  have split : j * q = j * (q - p) + j * p := by
    rw [← mul_add, Nat.sub_add_cancel pq.le]
  rw [split, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : j * (q - p) < p)] at rem
  have eq := Nat.mul_left_cancel pos (show j * (q - p) = j * (q - m) from
    le_antisymm (Nat.mul_le_mul_left _ (by omega)) (cost.trans rem.ge))
  omega


end ConductorDescent.Further.Range
