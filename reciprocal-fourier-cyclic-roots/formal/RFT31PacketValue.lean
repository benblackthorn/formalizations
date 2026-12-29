module

public import RFT31PacketOccur
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29

/-- Power product indexed by the quotient and remainder modulo three. -/
noncomputable abbrev term (u t : ℂ) (j : ℕ) : ℂ := t ^ (j/3) * u ^ (j%3)

/-- Weighted sum of the fifteen power products. -/
noncomputable abbrev readAt (u t : ℂ) (f : ℕ → ℕ) : ℂ :=
  ∑ j ∈ Finset.range 15, (f j : ℂ) * term u t j

theorem read_add (u t : ℂ) (f g : ℕ → ℕ) :
    readAt u t (plus f g) = readAt u t f + readAt u t g := by
  simp only [readAt, plus, Nat.cast_add, add_mul, Finset.sum_add_distrib]

theorem read_unit (u t : ℂ) {k : ℕ} (hk : k < 15) :
    readAt u t (single k) = term u t k := by
  unfold readAt
  rw [Finset.sum_eq_single k]
  · simp [single]
  · intro j _ hj
    simp [single, hj]
  · intro h
    exact (h (Finset.mem_range.mpr hk)).elim

theorem read_counts (u t : ℂ) (f : ℕ → ℕ) (hf : ∀ j, f j < 15) (m : ℕ) :
    readAt u t (counts f m) = ∑ j ∈ Finset.range m, term u t (f j) := by
  induction m with
  | zero => simp [readAt, counts]
  | succ m ih =>
    rw [counts, read_add, read_unit _ _ (hf m), ih, Finset.sum_range_succ]

theorem target_slot (u t : ℂ) : readAt u t (single 6) = t^2 := by
  rw [read_unit _ _ (by decide : 6 < 15)]
  change t^2 * u^0 = t^2
  rw [pow_zero, mul_one]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29
