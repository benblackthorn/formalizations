module

public import ConductorDescent.Further.Matrix.Small
import Mathlib.Tactic.Linarith

/-!
# Odd divisors of the completed determinant

Two small values of m need the parity of the determinant once more.
For an even determinant, remove a factor of two at the outset.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {d : ℤ} {l c w : ℕ}


theorem Split.odd (h : Split d (l+1) c) (cross : 1 ≤ c) (odd : ¬ Even d) :
    d.natAbs ≤ comparisonBound (l+2) := by
  rw [bound_eq]
  have rest := Nat.odd_iff.mp (Int.not_even_iff_odd.mp odd).natAbs
  by_cases tiny : l = 0
  · subst l
    have := h.half cross
    norm_num at this ⊢
    omega
  have lo : 1 ≤ l := by omega
  by_cases single : c = 1
  · subst c
    exact (h.single odd lo).trans (single_bound (Nat.one_le_two_pow))
  by_cases two : c = 2
  · subst c
    rcases h.two with one | f
    · exact one.trans (Nat.le_add_right _ _)
    have t := f.one_odd odd lo lo
    simpa [pow_add, sq] using t
  have t := h.many (by omega)
  by_cases small : l = 1
  · subst l
    norm_num at t ⊢
    omega
  have h4 : 4 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ l by omega)
  exact Nat.le_of_mul_le_mul_left (t.trans (many_bound h4)) (by decide : 0 < 2)

theorem Split.divisor (h : Split d (l+1) c) (cross : 1 ≤ c)
    (nz : d ≠ 0) (ow : Odd w) (dvd : w ∣ d.natAbs) :
    w ≤ comparisonBound (l+2) := by
  have pos := Int.natAbs_pos.mpr nz
  by_cases even : Even d
  · have together := (Nat.coprime_two_right.mpr ow).mul_dvd_of_dvd_of_dvd dvd
      (even_iff_two_dvd.mp even.natAbs)
    have t := (Nat.le_of_dvd pos together).trans (h.half cross)
    rw [bound_eq]
    omega
  exact (Nat.le_of_dvd pos dvd).trans (h.odd cross even)

theorem pure_bound (l : ℕ) : 2 ^ (l+1) - 1 ≤ comparisonBound (l+2) := by
  rw [bound_eq, pow_succ]
  have h : 0 < 2 ^ l := by positivity
  generalize 2 ^ l = m at *
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [Nat.succ_sub_one, show j.succ * 2 - 1 = 2*j+1 by omega]
  nlinarith

end ConductorDescent.Further.Minors
