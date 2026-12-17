module

public import PolynomialSums
import PSNonempty
import PSResults

/-! Cubics with a dimension threshold strictly larger than the entropy.
In the conditional example both the conditioning event and its exceptional
subevent have positive probability. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

private theorem scale {C : ℕ} (hC : 0 < C) :
    let k := 4 * C
    4 ≤ k ∧ C * (2 * k) ≤ k ^ 2 ∧ C * (2 + k) ≤ 2 * k * k ^ 2 := by
  intro k
  have hk : 4 ≤ k := by unfold k; omega
  have hn : C * (2 * k) ≤ k ^ 2 := by
    rw [← Nat.mul_assoc, sq]
    exact Nat.mul_le_mul_right _ (by unfold k; omega)
  exact ⟨hk, hn, (Nat.mul_le_mul_left C (show 2 + k ≤ 2 * k by omega)).trans
    (hn.trans (Nat.le_mul_of_pos_left _ (by omega)))⟩

/-- With a nonzero fixed mask and a full-dimensional sum, the failure exponent
can be taken to be at least k. -/
theorem span_tail_applied :
    ∃ k : ℕ, 4 ≤ k ∧ Rare (fun f : Coeff (2 * k) 3 =>
      SpanSplit k (2 * k) (fun x y => eval f (x + y) + 1)) k := by
  obtain ⟨C, hC, tail⟩ := span_tail 2 le_rfl
  obtain ⟨hk, hn, hb⟩ := scale hC
  let k := 4 * C
  exact ⟨k, hk, tail (2 * k) k (2 * k) k (by omega) (by omega) le_rfl hn
    ((Nat.mul_le_mul_left C (by omega : k ≤ 2 + k)).trans hb) (fun _ _ => 1)⟩

/-- In dimension five a pair of entropy at least two can span four dimensions. -/
theorem span_lower_applied : 0 < Nat.card {f : Coeff 5 3 // SpanMono 2 4 f} := by
  obtain ⟨_, _, lower⟩ := span_lower 2 le_rfl
  exact Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le
    (lower 5 2 4 (by decide) (by decide) (by decide)))

/-- The dimension cutoff can lie strictly below the ambient dimension.
The conditional error is small even though some exceptions occur. -/
theorem localization_applied :
    ∃ C k : ℕ, 0 < C ∧ 2 ≤ k ∧
      let n := (C + 1) * k
      let big := Nat.card {f : Coeff n 3 // SpanMono k (C * k + 1) f}
      let anySize := Nat.card {f : Coeff n 3 // Mono k f}
      C * k < n ∧ 0 < big ∧ 0 < anySize ∧ big * 2 ^ k ≤ anySize := by
  obtain ⟨C, hC, bound⟩ := localization 2 le_rfl
  let k := C * (C + 1)
  let n := (C + 1) * k
  have hk : 2 ≤ k := (show 2 ≤ C + 1 by omega).trans (Nat.le_mul_of_pos_left _ hC)
  have hkn : k ≤ n := Nat.le_mul_of_pos_left _ (by omega)
  have hn : C * n ≤ k ^ 2 := by unfold n; rw [← mul_assoc, sq]
  have hb := (Nat.mul_le_mul_left C hkn).trans
    (hn.trans (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 2 ≤ 2 + 1)))
  have hr : C * k < n := by unfold n; rw [Nat.succ_mul]; omega
  obtain ⟨_, _, lower⟩ := span_lower 2 le_rfl
  have lower' := lower n k (C * k + 1) (by omega)
    ((Nat.le_mul_of_pos_left _ hC).trans (Nat.le_succ _)) hr
  exact ⟨C, k, hC, hk, hr, Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le lower'),
    bound n k k (by omega) hkn hn hb⟩

/-- At least two independent outputs are possible with a full-dimensional sum. -/
theorem span_parity_tail_applied :
    ∃ k : ℕ, 4 ≤ k ∧ Rare (SpanParityBad (n := 2 * k) (D := 3) (m := 2) k (2 * k) 0) k := by
  obtain ⟨C, hC, tail⟩ := span_parity_tail 2 le_rfl
  obtain ⟨hk, hn, hb⟩ := scale hC
  let k := 4 * C
  exact ⟨k, hk, tail (2 * k) k (2 * k) 2 k (by omega) (by omega) le_rfl hn hb 0⟩

/-- A pair of cubics with no bad parity satisfies the unmasked upper bound. -/
theorem span_parity_ceiling_applied :
    ∃ k : ℕ, 4 ≤ k ∧ ∃ (f : Fin 2 → Coeff (2 * k) 3),
      ¬ SpanParityBad k (2 * k) 0 f ∧ 2 ≤ k.choose 3 + k * k.choose 2 := by
  obtain ⟨k, hk, tail⟩ := span_parity_tail_applied
  obtain ⟨f, good⟩ := exists_good_of_rare tail (by omega)
  refine ⟨k, hk, f, good, ?_⟩
  simpa only [Finset.Icc_self, Finset.sum_singleton, show 2 * k - k = k by omega] using
    span_parity_ceiling 2 le_rfl (2 * k) k (2 * k) 2 (by omega) le_rfl f good

/-- A zero-gradient event on at least four of the thirty-two inputs. -/
theorem gradient_lower_applied : 0 < Nat.card {f : Coeff 5 3 // Hits 2 0 f} := by
  obtain ⟨_, _, lower⟩ := gradient_lower 2 le_rfl
  exact Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le
    (lower 5 2 (by decide) (by decide)))

/-- Sections with surjective input projection and at least 2^k hits are rare. -/
theorem projected_tail_applied :
    ∃ k : ℕ, 4 ≤ k ∧ Rare (ProjectedSection (n := 2 * k) (D := 3) k (2 * k)) k := by
  obtain ⟨C, hC, tail⟩ := projected_tail 2 le_rfl
  obtain ⟨hk, hn, hb⟩ := scale hC
  let k := 4 * C
  exact ⟨k, hk, tail (2 * k) k (2 * k) k (by omega) (by omega) le_rfl hn
    ((Nat.mul_le_mul_left C (by omega : k ≤ 2 + k)).trans hb)⟩

/-- The input projection has rank at least four in a five-dimensional section. -/
theorem projected_lower_applied : 0 < Nat.card {f : Coeff 5 3 // ProjectedSection 2 4 f} := by
  obtain ⟨_, _, lower⟩ := projected_lower 2 le_rfl
  exact Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le
    (lower 5 2 4 (by decide) (by decide) (by decide)))

end PolynomialSums.Examples
