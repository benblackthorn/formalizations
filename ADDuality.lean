module

public import ADLarge
public import ADPower
public import ADPhase
public import ADCosets
public import ADSpread

/-! Passage from large bias loss to the full range of the character theorem. -/

public section
noncomputable section
namespace ApproximateDuality

/-- Tensor powers handle small positive h. At h = 0 use equality in the triangle
inequality, which needs no lower bound on the order. -/
theorem rectangle_all {q : ℕ} {C : ℝ} (hq : 2 ≤ q) (hC : 5 ≤ C) (hl : largeCase q C)
    (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
    (kill : ∀ x : G, q • x = 0) (e : G → D → ℂ) (he : perfect e)
    (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ) (h : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) (hh : 0 ≤ h)
    (hh' : h ≤ bits (Fintype.card G))
    (hu : h < 1 → (∀ x, f x = 1) ∧ (∀ y, g y = 1))
    (hb : (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖) :
    rectangle p r e ((q : ℝ) ^ (C + 6) * Real.sqrt (bits (Fintype.card G) * h)) := by
  rcases le_or_gt 1 h with hh1 | hh1
  · refine rectangle_mono ?_ (hl G D kill e he p r f g h hf hg hh1 hb)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ q by omega)) (by linarith)) (Real.sqrt_nonneg _)
  obtain ⟨hu₁, hu₂⟩ := hu hh1
  simp only [hu₁, hu₂, mul_one] at hb
  rcases hh.eq_or_lt with h0 | hp
  · subst h
    simp only [neg_zero, Real.rpow_zero] at hb
    simpa using full_bias_rectangle p r e he hb
  have ho : 2 ≤ Fintype.card G := by
    have := Fintype.card_pos (α := G)
    by_contra! hc
    rw [show Fintype.card G = 1 by omega, Nat.cast_one, bits_one] at hh'
    exact (not_lt_of_ge hh') hp
  exact fix_phases hq kill he p r hC hp hh1 (one_le_bits (by exact_mod_cast ho)) hb
    (power_pieces hl kill he p r hp hb)

/-- The weighted theorem from the uniform per-scale cost bound. -/
theorem duality_of_scale
    (hs : ∃ A : ℝ, 0 ≤ A ∧ ∀ q : ℕ, 2 ≤ q → scaleEstimate q A) :
    duality := by
  obtain ⟨A, hA, ha⟩ := hs
  refine ⟨A + 8001 + 11 + 6, by linarith, fun q hq => ?_⟩
  exact rectangle_all hq (by linarith) (large_of_spread hq (by linarith)
    (spread_of_scale hq hA (ha q hq)))

end ApproximateDuality
