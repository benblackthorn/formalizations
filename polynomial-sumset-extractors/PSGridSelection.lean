module

public import PSGridScales

/-! Selection of a rectangle by maximizing its total excess. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n : ℕ} {T : V n → V n → ℝ} {A B : Finset (V n)} {τ : ℝ}

private def excess (T : V n → V n → ℝ) (τ : ℝ) (A B : Finset (V n)) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, (T x y - τ)

private theorem mean_iff_excess (hA : 0 < A.card) (hB : 0 < B.card) (δ : ℝ) :
    τ + δ ≤ gridPairMean T A B ↔ (A.card : ℝ) * B.card * δ ≤ excess T τ A B := by
  have harea : 0 < (A.card : ℝ) * B.card :=
    mul_pos (Nat.cast_pos.mpr hA) (Nat.cast_pos.mpr hB)
  rw [gridPairMean, le_div_iff₀' harea, mul_add, ← le_sub_iff_add_le']
  simp only [excess, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem excess_le_area (hτ : 0 ≤ τ) (hT : ∀ x y, |T x y| ≤ 1) :
    excess T τ A B ≤ (A.card : ℝ) * B.card := by
  calc
    excess T τ A B ≤ ∑ _x ∈ A, ∑ _y ∈ B, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.sum_le_sum fun y _ =>
        (sub_le_self _ hτ).trans ((le_abs_self _).trans (hT x y))
    _ = _ := by simp

private theorem exists_max_excess (T : V n → V n → ℝ) (τ : ℝ) (A₀ B₀ : Finset (V n)) :
    ∃ A ⊆ A₀, ∃ B ⊆ B₀, ∀ U ⊆ A₀, ∀ W ⊆ B₀, excess T τ U W ≤ excess T τ A B := by
  have hinit : (A₀, B₀) ∈ A₀.powerset ×ˢ B₀.powerset := by simp
  obtain ⟨⟨A, B⟩, hAB, hmax⟩ :=
    Finset.exists_max_image _ (Function.uncurry (excess T τ)) ⟨_, hinit⟩
  simp only [Finset.mem_product, Finset.mem_powerset] at hAB hmax
  exact ⟨A, hAB.1, B, hAB.2, fun U hU W hW => hmax (U, W) ⟨hU, hW⟩⟩

private theorem sum_nonneg_of_deletion {U : Finset (V n)} {f : V n → ℝ}
    (hU : U ⊆ A) (h : ∑ x ∈ A \ U, f x ≤ ∑ x ∈ A, f x) : 0 ≤ ∑ x ∈ U, f x := by
  rw [← Finset.sum_sdiff hU] at h
  exact (le_add_iff_nonneg_right _).mp h

/-- A rectangle of maximum excess retains at least a `1 / p` fraction of each side.
Every nonempty restriction of either side alone has mean at least `τ`. -/
theorem grid_selection : GridSelection := by
  intro n p T A₀ B₀ τ hp hτ hT hmean
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hinit : 0 < A₀.card * B₀.card := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [gridPairMean, ← Nat.cast_mul, hzero, Nat.cast_zero, div_zero] at hmean
    exact (add_pos_of_nonneg_of_pos hτ (one_div_pos.mpr hp')).not_ge hmean
  have hA₀ := Nat.pos_of_mul_pos_right hinit
  have hB₀ := Nat.pos_of_mul_pos_left hinit
  obtain ⟨A, hA, B, hB, hmax⟩ := exists_max_excess T τ A₀ B₀
  have harea : A₀.card * B₀.card ≤ A.card * B.card * p := by
    have hlower := (mean_iff_excess hA₀ hB₀ _).mp hmean
    rw [mul_one_div] at hlower
    have hupper := (hmax A₀ (by rfl) B₀ (by rfl)).trans (excess_le_area hτ hT)
    exact_mod_cast (div_le_iff₀ hp').mp (hlower.trans hupper)
  have hpos := Nat.pos_of_mul_pos_right (hinit.trans_le harea)
  have hApos := Nat.pos_of_mul_pos_right hpos
  have hBpos := Nat.pos_of_mul_pos_left hpos
  refine ⟨A, hA, B, hB, ?_, ?_, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hB₀
    rw [Nat.mul_right_comm A.card p]
    exact harea.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ (Finset.card_le_card hB)))
  · apply Nat.le_of_mul_le_mul_left _ hA₀
    rw [← Nat.mul_assoc]
    exact harea.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_right _ (Finset.card_le_card hA)))
  · intro U hU hUne
    rw [← add_zero τ, mean_iff_excess (Finset.card_pos.mpr hUne) hBpos, mul_zero, excess]
    exact sum_nonneg_of_deletion hU (hmax (A \ U) (Finset.sdiff_subset.trans hA) B hB)
  · intro W hW hWne
    rw [← add_zero τ, mean_iff_excess hApos (Finset.card_pos.mpr hWne), mul_zero, excess,
      Finset.sum_comm]
    apply sum_nonneg_of_deletion hW
    rw [Finset.sum_comm, Finset.sum_comm (s := B)]
    exact hmax A hA (B \ W) (Finset.sdiff_subset.trans hB)

end PolynomialSums
