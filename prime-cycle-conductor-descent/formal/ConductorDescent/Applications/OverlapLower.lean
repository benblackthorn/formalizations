module

public import ConductorDescent.Applications.BinaryOverlap
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Lower bound from divisibility by five

For each nonnegative multiple L of five no other multiple of five
lies strictly between L and L+5. Summing the resulting inequality
over the lines bounds their second factorial moment from below.
-/

public section

namespace ConductorDescent.BinaryOverlap

private theorem gap {c L : ℕ} (hc : 5 ∣ c) (hl : 5 ∣ L) :
    (2 * L + 4) * c ≤ (c * c - c) + L * (L + 5) := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, hj⟩ := hl
  have hh : c * (L + 5) + L * c ≤ c * c + L * (L + 5) := by
    rcases le_or_gt i j with h | h
    · have ha : c ≤ L := by omega
      have hb : c ≤ L + 5 := by omega
      have hf := Nat.mul_le_mul_left L hb
      have he := Nat.mul_le_mul_right (L + 5 - c) ha
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at he
      omega
    have ha : L ≤ c := by omega
    have hb : L + 5 ≤ c := by omega
    have hf := Nat.mul_le_mul_left c hb
    have he := Nat.mul_le_mul_right (c - (L + 5)) ha
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at he
    omega
  rw [Nat.mul_comm c, Nat.add_mul] at hh
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem overlap_lower (S : Finset (ZMod 29))
    (h : ∀ q ∈ parameters, 5 ∣ (line S q).card) {L : ℕ} (hl : 5 ∣ L) :
    (2 * L + 4) * (14 * (S.card * S.card)) ≤
      (∑ q ∈ parameters, (line S q).offDiag.card) + 14 * 29 * (L * (L + 5)) := by
  rw [← line_total, Finset.mul_sum, ← parameter_count, ← smul_eq_mul parameters.card,
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.offDiag_card]
  exact gap (h q hq) hl

end ConductorDescent.BinaryOverlap
