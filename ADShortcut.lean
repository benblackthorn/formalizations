module

public import ADReturn
public import ADSlope

/-! The binary shortcut in Section 3.1. -/

public section
noncomputable section

namespace ApproximateDuality

/-- The entropy of t draws reaches three quarters of the ambient log size once
tα ≥ 6(1+48C). This uses compression at η = 1/6, with no noise estimate. -/
theorem binary_spread (hc : compression) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (G : Type) [Fintype G] [AddCommGroup G], (∀ x : G, 2 • x = 0) →
      ∀ (p : Law G) (a : ℝ) (t : ℕ), 0 < a → hasSlope p a → K ≤ t * a →
      3 * bits (Fintype.card G) / 4 ≤ -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2) := by
  obtain ⟨C, hC, hcomp⟩ := rect_of_compression hc
  refine ⟨6 * (1 + 48 * C), by linarith, ?_⟩
  intro G _ _ hG p a t ha hs ht
  have ht' : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by
    rintro rfl
    norm_num at ht
    linarith)
  let μ := fun _ : Fin t => differenceLaw p
  let ν := returnLaw μ (returnMass_difference_pos (fun _ : Fin t => p))
  let D := -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2)
  let n := bits (Fintype.card G)
  have hD : 0 ≤ D := collisionEntropy_sum_nonneg t (fun _ => p)
  obtain ⟨B, hupper, hsize, hrecord⟩ := hcomp 2 t le_rfl ht' G hG (fun _ => p) (1/6)
    (by norm_num) (by norm_num)
  let E := ∑ x, ν.mass x * logSize (B x)
  let R := recordEntropy ν (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x)
  have hE : E ≤ (1 + 1/6) * D := by norm_num [E, D, ν, μ] at hsize ⊢; exact hsize
  have hR : R ≤ C * (2 : ℝ)^3 * D / (1/6) := by norm_num [R, D, ν, μ] at hrecord ⊢; exact hrecord
  have hcost : (t : ℝ) * a * (n - E) ≤ (1 + 48*C) * D := by
    calc
      _ = ∑ z, ν.mass z * ((t : ℝ) * a * (n - logSize (B z))) := by
        unfold E
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ν.total]
        simp only [one_mul, mul_left_comm (ν.mass _) ((t : ℝ) * a), ← Finset.mul_sum]
      _ ≤ ∑ z, ν.mass z * ∑ _ : Fin t, collision p (B z) := by
        apply Finset.sum_le_sum
        intro z _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (slope_entropy hs (B z)) (Nat.cast_nonneg t)) (ν.nonneg z)
      _ ≤ D + R := hupper
      _ ≤ _ := by linarith
  have h6 : n - E ≤ D / 6 := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right ht (show 0 ≤ n - E by linarith)
    have h'' := mul_lt_mul_of_pos_left h (show 0 < 6 * (1 + 48 * C) by linarith)
    linarith
  change 3 * n / 4 ≤ D
  linarith

end ApproximateDuality
