module

public import ConductorDescent.Further.Range.Directions
import Mathlib.Tactic.Linarith

/-!
# Counting directions in two rows

A common bound applies at every lag. With unlike signs, the
two full block counts cannot be equal once either exceeds two.
-/

public section

namespace ConductorDescent.Further.Range

variable {H p q r j h : ℕ}

theorem pairs_expand (h : ℕ) : pairs h = h * h - h := by
  rw [pairs, Nat.mul_sub, mul_one]

theorem pairs_step (h : ℕ) : pairs (h + 1) = pairs h + 2 * h := by
  rw [pairs_expand, pairs_expand]
  have : h ≤ h * h := Nat.le_mul_self h
  rw [Nat.succ_mul, Nat.mul_succ]
  omega

theorem pairs_cap (lo : 11 ≤ p) (small : InPrimaryRange p H)
    (len : h * p ≤ H) : 2 * pairs h + 1 ≤ p := by
  by_cases zero : h = 0
  · subst h
    simpa [pairs] using (show 1 ≤ p by omega)
  have low := (Nat.le_mul_of_pos_left p (show 0 < h by omega)).trans len
  have b := (Nat.le_div_iff_mul_le (show 0 < p by omega)).mpr len
  have bound := (primary_slack p H lo low small).2.1
  change 1 ≤ (p : ℤ) - 2 * (↑(H / p) : ℤ) * (↑(H / p) - 1) at bound
  have cap : 2 * pairs (H / p) + 1 ≤ p := by
    generalize H / p = n at b bound ⊢
    unfold pairs
    zify [show 1 ≤ n by omega]
    linarith only [bound]
  have := pairs_mono b
  omega

private theorem asym (lo : 11 ≤ p) (cap : 2 * pairs h + 1 ≤ p) (le : j ≤ h)
    (eq : h = j → h ≤ 2) : pairs h + pairs j + 3 < p := by
  by_cases tiny : h ≤ 2
  · have u := pairs_mono tiny
    have v := pairs_mono (le.trans tiny)
    change _ ≤ 2 at u v
    omega
  have bound := pairs_mono (show j ≤ h - 1 by omega)
  have step := pairs_step (h - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ h by omega)] at step
  omega

theorem mixed_count (lo : 11 ≤ p) (small : InPrimaryRange p H)
    (left : p ≤ r) (right : p ≤ q) (u : H = h * r) (v : H = j * q + 2) :
    pairs h + pairs j + 3 < p := by
  have equal (e : h = j) : h ≤ 2 := by
    subst j
    have dv : h ∣ 2 := (Nat.dvd_add_iff_right (dvd_mul_right h q)).mpr
      (by rw [← v, u]; exact dvd_mul_right _ _)
    exact Nat.le_of_dvd (by decide) dv
  rcases le_total j h with le | le
  · exact asym lo (pairs_cap lo small ((Nat.mul_le_mul_left h left).trans u.ge)) le equal
  rw [add_comm (pairs h)]
  exact asym lo (pairs_cap lo small ((Nat.mul_le_mul_left j right).trans (by omega))) le
    (fun eq => eq.symm ▸ equal eq.symm)


end ConductorDescent.Further.Range
