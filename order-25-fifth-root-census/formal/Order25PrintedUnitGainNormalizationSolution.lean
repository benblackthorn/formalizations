module

public import Order25PrintedUnitGainNormalizationStatement
import Order25FifthUnitNormalization

/-! Find a common scalar that normalizes the row and column gains to fifth roots. -/

public section

namespace LegendrePairs.Order25.FifthCensus

/-- The literal scalar normalization preserves both original permutations
and uses the same scalar for all 25 rows and all 25 columns. -/
theorem original_gain_common_scalar
    (H K : Square) (r c : Equiv.Perm Axis)
    (hH : ∀ i j, H i j ^ 5 = 1) (hK : ∀ i j, K i j ^ 5 = 1)
    (a b : Axis → ℂ) (h : ∀ i j, K i j = H (r i) (c j) * a i * b j) :
    (∀ i j, (a i * b j) ^ 5 = 1) ∧
    ∃ z : ℂ, z ≠ 0 ∧
      (∀ i, (a i * z) ^ 5 = 1) ∧ (∀ j, (b j / z) ^ 5 = 1) ∧
      ∀ i j, K i j = H (r i) (c j) * (a i * z) * (b j / z) := by
  have prod5 (i j : Axis) : (a i * b j) ^ 5 = 1 := by
    have e := hK i j
    rw [h i j, mul_assoc, mul_pow, hH (r i) (c j), one_mul] at e
    exact e
  let o : Axis := (0,0)
  have ha : a o ^ 5 ≠ 0 := by
    intro ha0
    have e := prod5 o o
    rw [mul_pow, ha0, zero_mul] at e
    exact zero_ne_one e
  have hz : b o ≠ 0 := by
    intro hb
    have e := prod5 o o
    rw [hb, mul_zero, zero_pow (by decide : (5 : ℕ) ≠ 0)] at e
    exact zero_ne_one e
  refine ⟨prod5,b o,hz,fun i => prod5 i o,?_,?_⟩
  · intro j
    have e : a o ^ 5 * b j ^ 5 = a o ^ 5 * b o ^ 5 := by
      simpa only [mul_pow] using (prod5 o j).trans (prod5 o o).symm
    rw [div_pow, mul_left_cancel₀ ha e, div_self (pow_ne_zero _ hz)]
  · intro i j
    rw [h i j, div_eq_mul_inv]
    calc
      H (r i) (c j) * a i * b j =
        (H (r i) (c j) * a i * b j) * (b o * (b o)⁻¹) := by
          rw [mul_inv_cancel₀ hz, mul_one]
      _ = H (r i) (c j) * (a i * b o) * (b j * (b o)⁻¹) := by ac_rfl

theorem printedUnitGainNormalization : printedUnitGainNormalizationClaim := by
  intro H K r c hH hK
  exact ⟨fun a b _ _ h => original_gain_common_scalar H K r c hH.1 hK.1 a b h,
    fixed_permutation_unit_iff_fifth H K r c hH.1 hK.1⟩

end LegendrePairs.Order25.FifthCensus
end
