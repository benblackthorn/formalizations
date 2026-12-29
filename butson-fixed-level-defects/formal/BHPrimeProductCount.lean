module

public import BHT11FifthTotals

public section

namespace Butson.PrimeClock.FifthCount

variable {p : ℕ} [Fact p.Prime]

/-- The zero label has p² more solutions than each nonzero label.
Count the excess once for each orthogonal pair of words. -/
theorem prime_total (r : ℕ) (m : ZMod p → ℕ)
    (uniform : ∀ t, t ≠ 0 → m 0 = m t + p^2) :
    total r m + p * (p - 1) * (p^r)^2 =
      m 0 * (p^r)^2 + p * (p - 1) * p^r := by
  have h0 := uniform 1 one_ne_zero
  have each (a b : Word p r) :
      m (label a b) = m 1 + p^2 * (if label a b = 0 then 1 else 0) := by
    by_cases h : label a b = 0
    · rw [ite_eq_left h, h, h0, mul_one]
    · rw [ite_eq_right h, mul_zero, add_zero]
      exact Nat.add_right_cancel ((uniform _ h).symm.trans h0)
  have split : total r m =
      m 1 * (p^r)^2 + p^2 * multiplicity (ℓ := p) r 0 := by
    unfold total multiplicity row
    simp only [each, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, word_card, Nat.cast_id]
    ring
  have count := counted (ℓ := p) r 0
  rw [ite_eq_left rfl] at count
  have hp : p * (p - 1) + p = p^2 := by
    have h : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne p))
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, h, sq]
  rw [split, h0]
  calc
    _ = m 1 * (p^r)^2 + p * (p * multiplicity (ℓ := p) r 0) +
        p * (p - 1) * (p^r)^2 := by ring
    _ = (m 1 + p^2) * (p^r)^2 + p * (p - 1) * p^r := by
      refine Nat.add_right_cancel (show _ + p * p^r = _ + p * p^r from ?_)
      calc
        _ = m 1 * (p^r)^2 + p * (p * multiplicity (ℓ := p) r 0 + p^r) +
            p * (p - 1) * (p^r)^2 := by ring
        _ = m 1 * (p^r)^2 + (p * (p - 1) + p) * (p^r)^2 + p^2 * p^r := by
          rw [count]
          ring
        _ = _ := by
          conv_lhs => rw [hp]
          conv_rhs => rw [add_assoc, ← add_mul, hp]
          ring

end Butson.PrimeClock.FifthCount
