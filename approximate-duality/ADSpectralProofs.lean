module

public import ApproximateDuality
import ADFourierSum

/-! # Proofs of the spectral statements of Section 8

Each statement of `ApproximateDuality` is proved from the integrated development, reached
through `ADFourierSum`, which publicly imports `ADResults`:
* `lemNine` from `nine_holds`,
* `lemRel` from `relative_of_deficit` with `deficit_after_spread`,
* `tilt` from the coset bound `perfect.coset_parseval` and `tilt_cost_ge`,
* `lemSpec` from `spectrum_holds`,
* `fourierSum` from `fourier_sum`.

The bound `M₈ ≥ 8 log N_R` for the tilted law, `tilt_cost_ge`, is extracted here from the
argument of `tilt_deficit`, where it appears as an intermediate step. -/

public section
noncomputable section

namespace ApproximateDuality.Spectral

open Classical

/-- **The tilted law is costly.** Let `φ` take values in `[0, 1]` on a finite abelian group
`D`, and let every coset `y₀ + V` carry `∑_{y₀ + V} φ² ≤ 2^{logSize V / 10}`. For `R ≥ 1` let
`T` be the law with masses `φ(y)^{2R}/N_R`, `N_R = ∑_y φ(y)^{2R}`. Then every coset has
`T`-mass at most `2^{logSize V / 10}/N_R`, hence
`logSize V + 8 collision T V ≥ 8 bits N_R` for every subgroup `V`, that is `M₈(T) ≥ 8 log N_R`
for the one-entry list `T`. -/
theorem tilt_cost_ge {D : Type} [Fintype D] [AddCommGroup D] (φ : D → ℝ)
    (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∀ y, φ y ≤ 1) {R : ℕ} (hR : 1 ≤ R)
    (hcos : ∀ (V : AddSubgroup D) (y₀ : D),
      (∑ y, if y - y₀ ∈ V then φ y ^ 2 else 0) ≤ (2 : ℝ) ^ (logSize V / 10))
    (T : Law D) (hT : ∀ y, T.mass y = φ y ^ (2 * R) / ∑ w, φ w ^ (2 * R))
    (V : AddSubgroup D) :
    8 * bits (∑ w, φ w ^ (2 * R)) ≤ logSize V + 8 * collision T V := by
  have hN0 : 0 ≤ ∑ w, φ w ^ (2 * R) := Finset.sum_nonneg fun w _ => pow_nonneg (hφ0 w) _
  have hN : 0 < ∑ w, φ w ^ (2 * R) := by
    refine lt_of_le_of_ne hN0 fun h => ?_
    have h1 := T.total
    simp only [hT, ← h, div_zero, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  have hr : ∀ x, cosetMass T V x ≤
      (2 : ℝ) ^ (logSize V / 10) * (∑ w, φ w ^ (2 * R))⁻¹ := by
    intro x
    calc cosetMass T V x
        = ∑ z, if z - x ∈ V then φ z ^ (2 * R) * (∑ w, φ w ^ (2 * R))⁻¹ else 0 := by
          unfold cosetMass
          exact Finset.sum_congr rfl fun z _ => by rw [hT z, div_eq_mul_inv]
      _ ≤ ∑ z, if z - x ∈ V then φ z ^ 2 * (∑ w, φ w ^ (2 * R))⁻¹ else 0 :=
          Finset.sum_le_sum fun z _ => by
            split_ifs
            · exact mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (hφ0 z) (hφ1 z) (by omega)) (inv_nonneg.2 hN0)
            · exact le_rfl
      _ = (∑ z, if z - x ∈ V then φ z ^ 2 else 0) * (∑ w, φ w ^ (2 * R))⁻¹ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
      _ ≤ (2 : ℝ) ^ (logSize V / 10) * (∑ w, φ w ^ (2 * R))⁻¹ :=
          mul_le_mul_of_nonneg_right (hcos V x) (inv_nonneg.2 hN0)
  have hc := collision_of_atom_bound T V _ hr
  rw [bits_mul (Real.rpow_pos_of_pos two_pos _).ne' (inv_ne_zero hN.ne'), bits_rpow_two,
    bits_inv] at hc
  have hl := logSize_nonneg V
  linarith

/-- `lem:nine` holds, from the uniform estimate `nine_holds` applied to the least cost. -/
theorem lemNine_verified : lemNine := by
  obtain ⟨C, hC, h9⟩ := nine_holds
  exact ⟨C, hC, fun q hq F _ _ kill k hk p s M hs hM t ht =>
    h9 q hq F kill k hk p s M hs (fun B => hM.2 ⟨B, rfl⟩) t ht⟩

/-- `lem:rel` holds, from `relative_of_deficit`, whose contraction step is
`deficit_after_spread` (the tilted law of `tilt_deficit` with the coset bound). -/
theorem lemRel_verified : lemRel := by
  obtain ⟨A, hA, h9⟩ := nine_holds
  obtain ⟨C, hC, hrel⟩ := relative_of_deficit hA h9 (deficit_after_spread h9)
  refine ⟨C, hC, ?_⟩
  intro q hq F _ _ kill Y β hβ hβ1 r hY t ht
  exact hrel q hq F kill Y β hβ hβ1 hY t ht

/-- Claim `tilt` holds: the coset bound is `perfect.coset_parseval`, and the bound on `M₈` for
the tilted law follows from `tilt_cost_ge` and the assumption on `log N_R`. -/
theorem tilt_verified : tilt := by
  intro G D _ _ _ _ e he P r φ hP
  have hφ : ∀ y, φ y = ‖weightedCoeff e P (fun _ => 1) y‖ := fun y => by
    simp only [φ, weightedCoeff, mul_one]
  have hcos : ∀ (V : AddSubgroup D) (y₀ : D),
      (∑ y, if y - y₀ ∈ V then φ y ^ 2 else 0) ≤ (2 : ℝ) ^ (logSize V / 10) := by
    intro V y₀
    simp only [hφ]
    exact he.coset_parseval P hP V y₀
  refine ⟨hcos, ?_⟩
  intro R hR deficit hdef T hT V
  have h := tilt_cost_ge φ (fun y => norm_nonneg _)
    (fun y => (hφ y).symm ▸ norm_weightedCoeff_one_le he P y) hR hcos T hT V
  exact le_trans (by linarith : 2 * deficit ≤ 8 * bits (∑ w, φ w ^ (2 * R))) h

/-- `lem:spec` holds, from `spectrum_holds` applied to the full spectrum. -/
theorem lemSpec_verified : lemSpec := by
  obtain ⟨C, hC, hsp⟩ := spectrum_holds
  refine ⟨C, hC, ?_⟩
  intro q hq G D _ _ _ _ kill e he k hk p s M hs hM f hf u hu coeff K
  obtain ⟨B, hB⟩ := hM.1
  have hM0 : 0 ≤ M := by
    rw [← hB]
    exact add_nonneg (logSize_nonneg B)
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => collision_nonneg (p i) B))
  have hcoeff : ∀ y, weightedCoeff e (sumLaw p) f y = coeff y := fun y => by
    simp only [coeff, weightedCoeff, sumLaw_mass]
  exact hsp q hq G D kill e he k hk p s M hs hM0 (fun H => hM.2 ⟨H, rfl⟩) f hf u hu _
    fun y hy => (hcoeff y).symm ▸ (Finset.mem_filter.mp hy).2

/-- Claim `fourier-sum` holds, from `fourier_sum` (the Fourier sum without extra bits). -/
theorem fourierSum_verified : fourierSum := by
  obtain ⟨C, hC, -, h⟩ := fourier_sum
  refine ⟨C, hC, ?_⟩
  intro q hq G D _ _ _ _ kill e he k hk p s M hs hM t T hT
  have h1 := h q hq G D kill e he k hk p s M hs hM t hT
  simpa only [weightedCoeff, sumLaw_mass, mul_one] using h1

end ApproximateDuality.Spectral
