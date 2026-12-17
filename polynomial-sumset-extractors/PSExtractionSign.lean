module

public import PolynomialSums
import Mathlib.Basic.Complex.BigOperators

/-! Agreement with a bit determined by the second summand. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- The uniform law on a set of at least `2 ^ k` words has min-entropy at least `k`
and gives each real function its average over the set. -/
theorem uniform_law {n k : ℕ} (A : Finset (V n)) (hA : 2 ^ k ≤ A.card) :
    ∃ p : Law n, p.MinEntropyAtLeast k ∧
      ∀ g : V n → ℝ, (∑ x, p.mass x * g x) = (A.card : ℝ)⁻¹ * ∑ x ∈ A, g x := by
  have hpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr ((Nat.two_pow_pos k).trans_le hA)
  let mass (x : V n) : ℝ := if x ∈ A then (A.card : ℝ)⁻¹ else 0
  have avg (g : V n → ℝ) : (∑ x, mass x * g x) = (A.card : ℝ)⁻¹ * ∑ x ∈ A, g x := by
    simp only [mass, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  have nonneg (x : V n) : 0 ≤ mass x := by
    exact ite_nonneg (inv_nonneg.mpr hpos.le) le_rfl
  have total : ∑ x, mass x = 1 := by
    simpa [hpos.ne'] using avg (fun _ => 1)
  refine ⟨⟨mass, nonneg, total⟩, ?_, avg⟩
  intro x
  change mass x * (2 : ℝ) ^ k ≤ 1
  by_cases hx : x ∈ A
  · simp only [mass, ite_eq_left hx, inv_mul_le_one₀ hpos]
    exact_mod_cast hA
  · simp [mass, hx]

private theorem sign_product (a b : F) :
    bitSign b * bitSign a = if a = b then 1 else -1 := by
  have binary : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;> simp [bitSign]

/-- On uniform laws, the sign of a bit of the second sample turns weighted bias
into the absolute difference between agreement and disagreement probabilities. -/
theorem sumset_sign_bound_of_weighted_bias {n k b : ℕ} {f : V n → F}
    (hb : ∀ p q : Law n, p.MinEntropyAtLeast k → q.MinEntropyAtLeast k →
      ∀ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
        weightedBias p q u v (fun x y => f (x + y)) ≤ 1 / (2 : ℝ) ^ b) :
    SumsetSignBound k b f := by
  intro A B hA hB h
  obtain ⟨p, hp, avgA⟩ := uniform_law A hA
  obtain ⟨q, hq, avgB⟩ := uniform_law B hB
  have unit_norm : ‖(1 : ℂ)‖ = 1 := by simp [Complex.norm_def]
  have weight (y : V n) : ‖(bitSign (h y) : ℂ)‖ ≤ 1 := by
    unfold bitSign
    split <;> simp [unit_norm]
  have bound := hb p q hp hq (fun _ => 1) (fun y => bitSign (h y)) (fun _ => unit_norm.le) weight
  simp only [weightedBias, mul_one, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at bound
  simp only [mul_assoc, sign_product, ← Finset.mul_sum, avgA, avgB] at bound
  rw [← mul_assoc, ← mul_inv, inv_mul_eq_div] at bound
  exact bound

/-- For uniform samples from two large sets, weighting by the sign of a bit of the
second sample bounds the excess of agreements over disagreements. -/
theorem sumset_sign_bound_of_cubic_bias {C : ℕ} (hb : CubicBiasAt C) (n k l b : ℕ)
    (hl : 1 ≤ l) (hlk : l ≤ k) (hkn : k ≤ n) (hbpos : 1 ≤ b)
    (hsize : C * n * b ≤ (k - l) ^ 2) (f : Coeff n 3)
    (hf : ¬ Splits l (fun x y => eval f (x + y))) : SumsetSignBound k b (eval f) := by
  apply sumset_sign_bound_of_weighted_bias
  intro p q hp hq u v hu hv
  have rank : TableRankAtMost 0 (fun _ _ : V n => 0) := ⟨0, 0, by simp⟩
  have bound := hb n k l b 0 (by omega) hl hlk hkn hbpos hsize f hf p q hp hq u v hu hv _ rank 0
  simpa only [LinearMap.zero_apply, add_zero] using bound.le

end PolynomialSums
