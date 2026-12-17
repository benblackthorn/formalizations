module

public import ADResults

/-! Extending binary duality to arbitrarily small bias and to uniform subsets. -/

public section
noncomputable section
namespace ApproximateDuality

/-- Theorem 1.1 at every bias. For `h > n` the point bound costs `n ≤ √(nh)` bits. -/
theorem binary_all_bias (hb : binary) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ) (p r : Law (Fin n → ZMod 2)) (h : ℝ), 1 ≤ n → 0 ≤ h →
    (2 : ℝ) ^ (-h) ≤
      |∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1)| →
    rectangle p r dot (C * Real.sqrt (n * h)) := by
  obtain ⟨C, hC, hB⟩ := hb
  refine ⟨C, hC, fun n p r h hn h0 hbias => ?_⟩
  rcases le_or_gt h n with hhn | hhn
  · exact hB n p r h hn h0 hhn hbias
  · exact rectangle_mono (le_mul_of_one_le_left (Real.sqrt_nonneg _) hC)
      (binary_points p r h (Or.inr hhn.le) hbias)

open Classical in
/-- The set form of Theorem 1.1, conjectured by Ben-Sasson and Ron-Zewi. If nonempty sets
`S, T` of binary vectors have inner-product bias at least `2^(-h)` in absolute value, some
affine subspaces `x + H`, `y + K` carry a constant inner product and keep at least a
`2^(-C√(nh))` fraction of each set. Every `h ≥ 0` is allowed, so the bias may be perfect
or arbitrarily small and positive. -/
theorem sets_of_binary (hb : binary) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ) (S T : Finset (Fin n → ZMod 2)) (h : ℝ), 1 ≤ n → S.Nonempty → T.Nonempty →
    0 ≤ h →
    (2 : ℝ) ^ (-h) ≤
      |∑ x ∈ S, ∑ y ∈ T, (if dot x y = 0 then (1 : ℝ) else -1)| / (S.card * T.card) →
    ∃ (H K : AddSubgroup (Fin n → ZMod 2)) (x y : Fin n → ZMod 2),
      (2 : ℝ) ^ (-(C * Real.sqrt (n * h))) ≤
        ((S.filter (fun z => z - x ∈ H)).card : ℝ) / S.card ∧
      (2 : ℝ) ^ (-(C * Real.sqrt (n * h))) ≤
        ((T.filter (fun w => w - y ∈ K)).card : ℝ) / T.card ∧
      ∀ z w, z - x ∈ H → w - y ∈ K → dot z w = dot x y := by
  obtain ⟨C, hC, hB⟩ := binary_all_bias hb
  refine ⟨C, hC, fun n S T h hn hS hT h0 hbias => ?_⟩
  set p := uniformLaw S hS
  set r := uniformLaw T hT
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsum : ∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then (1 : ℝ) else -1) =
      (∑ x ∈ S, ∑ y ∈ T, (if dot x y = 0 then (1 : ℝ) else -1)) / (S.card * T.card) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        simp only [p, r, uniformLaw_mass, hx, hy, ↓reduceIte, mul_inv]
        ring
      · intro y _ hy
        simp [r, uniformLaw_mass, hy]
    · intro x _ hx
      simp [p, uniformLaw_mass, hx]
  have hbias' : (2 : ℝ) ^ (-h) ≤
      |∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1)| := by
    rw [hsum, abs_div, abs_of_pos (mul_pos hSpos hTpos)]
    exact hbias
  obtain ⟨H, K, x, y, hp, hr, hc⟩ := hB n p r h hn h0 hbias'
  refine ⟨H, K, x, y, ?_, ?_, hc⟩
  · rw [← cosetMass_uniformLaw S hS]
    exact hp
  · rw [← cosetMass_uniformLaw T hT]
    exact hr

end ApproximateDuality
