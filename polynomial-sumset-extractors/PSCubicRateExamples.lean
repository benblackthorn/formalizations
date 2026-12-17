module

public import PolynomialSums
import PSFurtherResults

/-! Cubic extraction at entropy `n/2` and saturation for a product of three bits. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

private theorem cubic_parameters {C : ℕ} (hC : 0 < C) :
    ∃ h : ℕ, 16 ≤ h ∧ 2 * C * (4 * h) ≤ (2 * h - h) ^ 2 ∧
      (2 * h - h) ^ 2 / (C * (4 * h)) = 4 ∧ (2 * h - h) ^ 3 / C = (4 * h) ^ 2 := by
  let h := 16 * C
  have hh : 16 ≤ h := by unfold h; omega
  have square : h ^ 2 = 4 * (C * (4 * h)) := by unfold h; ring
  have cube : h ^ 3 = (4 * h) ^ 2 * C := by unfold h; ring
  refine ⟨h, hh, ?_⟩
  rw [show 2 * h - h = h by omega, square, cube, Nat.mul_div_cancel _ hC,
    Nat.mul_div_cancel _ (Nat.mul_pos hC (by omega : 0 < 4 * h)), Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ (by decide), rfl, rfl⟩

/-- Two output bits give joint error at most one eighth. The probability of failing
extraction at bias one sixteenth and rank up to `2h` is at most `2^(-(4h)²)`. -/
theorem cubic_rate_applied :
    ∃ h : ℕ, 16 ≤ h ∧ ((2 : ℝ) ^ 2 - 1) / 2 ^ (4 + 1) ≤ 1 / 2 ^ (2 + 1) ∧
      Rare (fun f : Fin 2 → Coeff (4 * h) 3 => ¬ Extracts (2 * h) 4 h f) ((4 * h) ^ 2) := by
  obtain ⟨C, hC, rate⟩ := cubic_rate
  obtain ⟨h, hh, size, hb, ht⟩ := cubic_parameters hC
  refine ⟨h, hh, ?_⟩
  simpa only [hb, ht] using
    rate (4 * h) (2 * h) h 2 (by omega) (by omega) size (by decide) hb.ge

/-- A single cubic passes the weighted and rectangle tests at every rank up to `2h`
and the one-sided sign test, except with probability at most `2^(-(4h)²)`. -/
theorem cubic_bit_rate_applied :
    ∃ h : ℕ, 16 ≤ h ∧
      Rare (fun f : Coeff (4 * h) 3 => ¬ ((∀ r : ℕ, r ≤ 2 * h → RobustSumTest (2 * h) 4 r 0 f) ∧
        SumsetSignBound (2 * h) 4 (eval f))) ((4 * h) ^ 2) := by
  obtain ⟨C, hC, rate⟩ := cubic_bit_rate
  obtain ⟨h, hh, size, hb, ht⟩ := cubic_parameters hC
  refine ⟨h, hh, ?_⟩
  simpa only [hb, ht, ← two_mul] using rate (4 * h) (2 * h) h (by omega) (by omega) size

/-- For the product of the first three bits on the four-bit cube, a correction of
rank at most six gives weighted bias one at min-entropy three. -/
theorem cubic_saturation_applied :
    ∃ (p : Law 4) (u v : V 4 → ℂ) (H : V 4 → V 4 → F),
      BiasInputs 3 p p u v ∧ TableRankAtMost 6 H ∧
      weightedBias p p u v (fun x y => (x + y) 0 * (x + y) 1 * (x + y) 2 + H x y) = 1 := by
  let xyz : Term 4 3 := ⟨{0, 1, 2}, by decide⟩
  let f : Coeff 4 3 := Pi.single xyz 1
  have value (x : V 4) : eval f x = x 0 * x 1 * x 2 := by
    simp [f, eval, Pi.single_apply, xyz, mon, mul_assoc]
  obtain ⟨p, u, v, H, inputs, rank, bias⟩ := cubic_saturation 4 3 (by decide) f
  exact ⟨p, u, v, H, inputs, rank, by simpa only [value] using bias⟩

end PolynomialSums.Examples
