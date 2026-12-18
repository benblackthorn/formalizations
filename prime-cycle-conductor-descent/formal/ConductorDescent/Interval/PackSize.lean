module

public import ConductorDescent.Interval.TimePacking

/-!
# The number and parity of the parts

Reserving any specified part in the list improves the bound
whenever it is larger than the least prime.
-/

public section

namespace ConductorDescent.Interval.Time

variable {k p : ℕ} {X : Multiset ℂ} {L : List ℕ}

theorem Packing.reserve (h : Packing k X L) (ko : Odd k) (least : p = k.minFac) :
    p * L.length ≤ L.sum ∧ (∃ i, L.sum = L.length + 2 * i) ∧
      ∀ q ∈ L, q + p * L.length ≤ p + L.sum := by
  induction h with
  | nil => exact ⟨by simp, ⟨0, rfl⟩, fun q h => by simp at h⟩
  | @cons r a _ _ rp dv _ _ ih =>
    obtain ⟨size, ⟨i, sign⟩, bound⟩ := ih
    obtain ⟨j, odd⟩ := ko.of_dvd_nat dv
    have lo := Nat.minFac_le_of_dvd rp.two_le dv
    rw [List.sum_cons, List.length_cons, Nat.mul_succ]
    refine ⟨by omega, ⟨i + j, by omega⟩, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | rem
    · omega
    · have := bound q rem
      omega

theorem Packing.limit {H : ℕ} (h : Packing k X L) (ko : Odd k) (least : p = k.minFac)
    (len : X.card = 2 * H) : L.length ≤ 2 * (H / p) := by
  obtain ⟨weight, ⟨i, parity⟩, _⟩ := h.reserve ko least
  rw [h.total, len] at weight parity
  have even : L.length = 2 * (L.length / 2) := by omega
  have pos : 0 < p := least ▸ Nat.minFac_pos k
  have le : L.length / 2 ≤ H / p := by
    rw [Nat.le_div_iff_mul_le pos, mul_comm]
    have bound : 2 * (p * (L.length / 2)) ≤ 2 * H := by
      rw [mul_left_comm, ← even]
      exact weight
    omega
  omega

end ConductorDescent.Interval.Time
