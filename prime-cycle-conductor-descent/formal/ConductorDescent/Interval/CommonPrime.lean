module

public import ConductorDescent.Statements.PhaseFibre
import ConductorDescent.Boundary.Splitting

/-!
# The common prime and the number of cycles

Two distinct prime factors of an odd alphabet cannot both divide a
completed length through four least primes. In the single-cycle range
the completed length itself is the only possible prime.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {k p q r H : ℕ} {G : Type u} [Group G] [Fintype G]

/-- At most one prime can divide both the alphabet order and the
positive completed length. The quotient counts one to four cycles. -/
theorem common_prime_bounds (ko : Odd k) (least : p = k.minFac)
    (pos : 0 < H) (len : H ≤ 4 * p) (rp : r.Prime) (rd : r ∣ k) (rh : r ∣ H) :
    (∀ q : ℕ, q.Prime → q ∣ k → q ∣ H → q = r) ∧
    H = H / r * r ∧ 1 ≤ H / r ∧ H / r ≤ 4 := by
  have pr : p ≤ r := least ▸ Nat.minFac_le_of_dvd rp.two_le rd
  have eq := Nat.div_mul_cancel rh
  have low : 0 < p := by omega
  refine ⟨?_, eq.symm, Nat.div_pos (Nat.le_of_dvd pos rh) rp.pos, ?_⟩
  · intro q qp qd qh
    by_contra ne
    have cop := qp.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq qp rp).mp ne)
    have small := (Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd qh rh)).trans len
    have pq : p ≤ q := least ▸ Nat.minFac_le_of_dvd qp.two_le qd
    have q3 := odd_ge_three qp (ko.of_dvd_nat qd)
    have r3 := odd_ge_three rp (ko.of_dvd_nat rd)
    obtain ⟨i, hi⟩ := ko.of_dvd_nat qd
    obtain ⟨j, hj⟩ := ko.of_dvd_nat rd
    by_cases big : 4 < q
    · exact small.not_gt ((Nat.mul_lt_mul_of_pos_right big low).trans_le
        (Nat.mul_le_mul_left _ pr))
    · rw [mul_comm q] at small
      exact small.not_gt ((Nat.mul_lt_mul_of_pos_right (by omega : 4 < r) low).trans_le
        (Nat.mul_le_mul_left _ pq))
  · exact Nat.le_of_mul_le_mul_right (eq.le.trans (len.trans (Nat.mul_le_mul_left 4 pr))) rp.pos

end ConductorDescent.Interval
