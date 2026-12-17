module

public import PolynomialSums
import PSResults
import PSFlatProbability
import PSGradient
import PSSpanGeometry

/-! Cubic polynomials with zero masks and zero gradient prescriptions.
For each upper bound we take k equal to sixteen times its threshold constant. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

/-- For quartics, the two estimates at minimum span and the gradient estimate
follow by instantiating all of their supporting estimates together. -/
theorem quartic_reductions : RectangleTail 3 ∧ FlatWitness 3 ∧ GradientTail 3 :=
  ⟨rectangle_of_span span_tail 3 (by decide),
   flat_witness_of_span span_lower 3 (by decide),
   gradient_tail_of_estimates 3 (by decide) (concentration_tail 3 (by decide))
     (selection 3 (by decide)) (relation_count 3 (by decide)) (moment_bound 3 (by decide))⟩

private theorem cubic_bounds {C : ℕ} (hC : 0 < C) :
    let k := 16 * C
    16 ≤ k ∧ C * k ≤ k ^ 2 ∧ C * k ^ 2 ≤ k ^ 3 := by
  let k := 16 * C
  have h : C ≤ k := by omega
  exact ⟨by omega, (Nat.mul_le_mul_right k h).trans_eq (sq k).symm,
    (Nat.mul_le_mul_right (k ^ 2) h).trans_eq (pow_succ' k 2).symm⟩

/-- On the full cube, the unmasked table splits with probability at most 2^(-k²). -/
theorem rectangle_tail_applied :
    ∃ k : ℕ, 16 ≤ k ∧
      Rare (fun f : Coeff k 3 => Splits k (fun x y => eval f (x + y))) (k ^ 2) := by
  obtain ⟨C, hC, tail⟩ := rectangle_tail 2 le_rfl
  let k := 16 * C
  obtain ⟨hk, hn, hb⟩ := cubic_bounds hC
  refine ⟨k, hk, ?_⟩
  simpa only [Pi.zero_apply, add_zero] using tail k k (k ^ 2) (by omega) le_rfl hn hb 0

/-- In dimension three some polynomial of degree at most three is constant on the full sumset. -/
theorem flat_witness_applied : ∃ f : Coeff 3 3, Mono 3 f := by
  obtain ⟨C, _, lower⟩ := flat_witness 2 le_rfl
  have bound := lower 3 3 (by decide) le_rfl
  have positive := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le bound)
  obtain ⟨f, hf⟩ := (Nat.card_pos_iff.mp positive).1
  exact ⟨f, hf⟩

/-- For two unmasked outputs, the bound covers all three nonzero parities. -/
theorem parity_tail_applied :
    ∃ k : ℕ, 16 ≤ k ∧ Rare (ParityBad (n := k) (D := 3) (m := 2) k 0) (k ^ 2) := by
  obtain ⟨C, hC, tail⟩ := parity_tail 2 le_rfl
  let k := 16 * C
  obtain ⟨hk, hn, _⟩ := cubic_bounds hC
  have hb : C * (2 + k ^ 2) ≤ k ^ 3 := by
    have hsq : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
    calc
      _ ≤ C * (2 * k ^ 2) := Nat.mul_le_mul_left C (by omega)
      _ = C * 2 * k ^ 2 := (mul_assoc _ _ _).symm
      _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ 3 := (pow_succ' k 2).symm
  exact ⟨k, hk, tail k k 2 (k ^ 2) (by omega) le_rfl hn hb 0⟩

/-- In dimension k, agreement with the zero prescription at all points is rare. -/
theorem gradient_tail_applied :
    ∃ k : ℕ, 16 ≤ k ∧ Rare (Hits (n := k) (D := 3) k 0) (k ^ 2) := by
  obtain ⟨C, hC, tail⟩ := gradient_tail 2 le_rfl
  let k := 16 * C
  obtain ⟨hk, ha, hb⟩ := cubic_bounds hC
  exact ⟨k, hk, tail k k (k ^ 2) (by omega) le_rfl ha (hb.trans_eq (pow_succ' k 2)) 0⟩

/-- In dimension k, the section bound tests all affine k-flats against the entire graph. -/
theorem section_tail_applied :
    ∃ k : ℕ, 16 ≤ k ∧ Rare (SectionHits (n := k) (D := 3) k) (k ^ 2) := by
  obtain ⟨C, hC, tail⟩ := section_tail 2 le_rfl
  let k := 16 * C
  obtain ⟨hk, hn, hb⟩ := cubic_bounds hC
  exact ⟨k, hk, tail k k (k ^ 2) (by omega) le_rfl hn hb⟩

private theorem zero_concentrated (k : ℕ) : Concentrated k 0 (0 : Coeff (2 * k) 3) := by
  have hdim : Module.finrank F (V (k / 2)) ≤ Module.finrank F (V (2 * k)) := by
    simp only [V, Module.finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp hdim
  refine ⟨Finset.univ.image e, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  · rw [spanDim, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← LinearMap.coe_range,
      Submodule.span_eq]
    have h := e.finrank_range_le
    rw [Module.finrank_pi, Fintype.card_fin] at h
    omega
  · intro x _
    funext i
    simp [grad, eval]

/-- The zero prescription gives bounds in dimensions k and 2k. In dimension 2k
the allowed span is large enough to contain the required number of hits. -/
theorem concentration_tail_applied :
    ∃ k : ℕ, 16 ≤ k ∧
      Rare (Concentrated (a := k) (D := 3) k 0) (k ^ 2) ∧
      Rare (Concentrated (a := 2 * k) (D := 3) k 0) (k ^ 2) ∧
      Concentrated k 0 (0 : Coeff (2 * k) 3) := by
  obtain ⟨C, hC, tail⟩ := concentration_tail 2 le_rfl
  let k := 16 * C
  obtain ⟨hk, ha, hb⟩ := cubic_bounds hC
  have hdim : C * (2 * k) ≤ k ^ 2 := by
    rw [← mul_assoc, sq]
    exact Nat.mul_le_mul_right k (by omega)
  exact ⟨k, hk, tail k k (k ^ 2) (by omega) le_rfl ha (hb.trans_eq (pow_succ' k 2)) 0,
    tail (2 * k) k (k ^ 2) (by omega) (by omega) hdim (Nat.mul_le_mul_right _ (by omega)) 0,
    zero_concentrated k⟩

end PolynomialSums.Examples
