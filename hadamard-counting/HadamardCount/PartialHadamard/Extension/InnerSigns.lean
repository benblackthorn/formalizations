/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.PartitionCompare
import HadamardCount.PartialHadamard.Extension.ConvexExtensionConcentration
import Mathlib.MeasureTheory.Measure.Real
public import HadamardCount.PartialHadamard.Core

/-!
# Step 3 of the proof of Lemma 4.2: large phases on a support

If `|c_j · θ| ≥ a` for every `j ∈ S`, the signs of the phases give a signed sum
`u = ∑_{j∈S} ε_j c_j` with `⟨u, θ⟩ ≥ a |S|`. For nonempty `S` and positive
`a`, `α` and `B`, suppose the Gram bounds
`∑_{j∉S} (c_j · θ)² ≥ α ‖θ‖²` and `∑_{j∈S} (c_j · θ)² ≤ B ‖θ‖²` hold for every `θ`.
The subgaussian estimate for `μ_S` and a union over all sign patterns bound the probability
of this event by `2^|S| exp(-α a² |S| / (2B))` (`largeColumnPhases_tail`).
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

/-- The signed sum `∑_{j∈S} ε_j c_j` of the columns in `S`. -/
@[expose]
noncomputable def signedColumnSum {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) (ε : S → Bool) : ExtensionSpace k :=
  ∑ j : S, (extensionSign (ε j) : ℝ) • columnVector A j.val

private theorem signedColumnSum_inner {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) (ε : S → Bool) (x : ExtensionSpace k) :
    ⟪signedColumnSum A S ε,x⟫_ℝ =
      ∑ j : S, (extensionSign (ε j) : ℝ)*phaseLinear A j.val x := by
  simp [signedColumnSum, sum_inner, real_inner_smul_left]

/-- For `B ≥ 0`, if `∑_{j∈S} (c_j · θ)² ≤ B ‖θ‖²` for every `θ`, then
`‖∑_{j∈S} ε_j c_j‖² ≤ |S| B`. -/
theorem signedColumnSum_sq_le {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) (ε : S → Bool) (B : ℝ) (hB : 0≤B)
    (hRestrict : ∀ x : ExtensionSpace k, (∑ j ∈ S, (phaseLinear A j x)^2) ≤
      B*‖x‖^2) :
    ‖signedColumnSum A S ε‖^2 ≤ (S.card:ℝ)*B := by
  let u := signedColumnSum A S ε
  by_cases hu : u=0
  · change ‖u‖^2 ≤ _
    rw [hu, norm_zero, zero_pow (by decide : (2:ℕ)≠0)]
    positivity
  have hs : 0<‖u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
    (fun j => (extensionSign (ε j) : ℝ)) (fun j => phaseLinear A j.val u)
  have hI : (∑ j : S, (extensionSign (ε j) : ℝ)*phaseLinear A j.val u) =
    ‖u‖^2 := by
    rw [← signedColumnSum_inner A S ε u]
    exact real_inner_self_eq_norm_sq _
  have hSum : (∑ j : S, (phaseLinear A j.val u)^2) =
      ∑ j ∈ S, (phaseLinear A j u)^2 :=
    Finset.sum_coe_sort S (fun j => (phaseLinear A j u)^2)
  rw [hI, hSum] at h
  have hsign (b : Bool) : (extensionSign b : ℝ)^2 = 1 := by
    rw [sq, ← Int.cast_mul, extensionSign_mul_self, Int.cast_one]
  simp only [hsign, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_one] at h
  have hh := (mul_le_mul_of_nonneg_left (hRestrict u) (by positivity : 0≤(S.card:ℝ)))
  change ‖u‖^2 ≤ _
  apply le_of_mul_le_mul_right _ hs
  nlinarith only [h.trans hh]

/-- The points with every phase in `S` large lie in the union, over the sign patterns `ε` on
`S`, of the half-spaces where the signed sum is large. -/
theorem largeColumnPhases_subset_iUnion {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) (a : ℝ) :
    {x : ExtensionSpace k | ∀ j ∈ S, a≤|phaseLinear A j x|} ⊆
      ⋃ ε : S → Bool, {x | a*(S.card:ℝ)≤⟪signedColumnSum A S ε,x⟫_ℝ} := by
  classical
  intro x hx
  let ε (j : S) : Bool := decide (0≤phaseLinear A j.val x)
  apply Set.mem_iUnion.mpr
  refine ⟨ε, ?_⟩
  change a*(S.card:ℝ) ≤ _
  rw [signedColumnSum_inner]
  have hl (j : S) :
      a≤(extensionSign (ε j) : ℝ)*phaseLinear A j.val x := by
    have h := hx j.val j.property
    by_cases ht : 0≤phaseLinear A j.val x
    · simpa [ε, ht, extensionSign, abs_of_nonneg ht] using h
    · simpa [ε, ht, extensionSign, abs_of_neg (lt_of_not_ge ht)] using h
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun j _ => hl j)
  simpa [Finset.sum_const, Fintype.card_coe, nsmul_eq_mul, mul_comm] using hh

/-- Let `S` be nonempty and `a`, `α` and `B` be positive. Suppose that
`∑_{j∉S} (c_j · θ)² ≥ α ‖θ‖²` and `∑_{j∈S} (c_j · θ)² ≤ B ‖θ‖²` for every `θ`.
Then the probability under `μ_S` that `|c_j · θ| ≥ a` for every `j ∈ S` is at most
`2^|S| exp(-α a² |S| / (2B))`. -/
theorem largeColumnPhases_tail {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (S : Finset (Fin n)) (hS : S.Nonempty) (a α B : ℝ)
    (ha : 0<a) (hα : 0<α) (hB : 0<B)
    (hGram : ∀ x, α*‖x‖^2≤retainedSquares A S x)
    (hRestrict : ∀ x : ExtensionSpace k, (∑ j ∈ S, (phaseLinear A j x)^2) ≤
      B*‖x‖^2) :
    (convexExtensionMeasure A S).real {x | ∀ j ∈ S, a≤|phaseLinear A j x|} ≤
      (2:ℝ)^S.card * Real.exp (-α*a^2*(S.card:ℝ)/(2*B)) := by
  classical
  let μ := convexExtensionMeasure A S
  let _ : IsProbabilityMeasure μ := convexExtensionMeasure_probability A S α hα hGram
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hTail (ε : S → Bool) :
      μ.real {x | a*(S.card:ℝ)≤⟪signedColumnSum A S ε,x⟫_ℝ} ≤
        Real.exp (-α*a^2*(S.card:ℝ)/(2*B)) := by
    let u := signedColumnSum A S ε
    change μ.real {x | a*(S.card:ℝ)≤⟪u,x⟫_ℝ} ≤ _
    by_cases hu : u=0
    · have hz : {x : ExtensionSpace k | a*(S.card:ℝ)≤⟪u,x⟫_ℝ} = ∅ := by
        ext x
        simp [hu, not_le_of_gt (mul_pos ha hs)]
      rw [hz, measureReal_empty]
      positivity
    have hNorm : 0<‖u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hd := signedColumnSum_sq_le A S ε B hB.le hRestrict
    have hM := (convexExtensionMeasure_subgaussian A S α hα hGram u).measure_ge_le
      (mul_nonneg ha.le hs.le)
    refine hM.trans (Real.exp_le_exp.mpr ?_)
    change -(a*(S.card:ℝ))^2/(2*(α⁻¹*‖u‖^2)) ≤ _
    have hden : 0 < 2*(α⁻¹*‖u‖^2) := by positivity
    have hD : 2*(α⁻¹*‖u‖^2) ≤ 2*(α⁻¹*((S.card:ℝ)*B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) (by norm_num)
    have hQ := div_le_div_of_nonneg_left (sq_nonneg (a*(S.card:ℝ))) hden hD
    calc
      _ ≤ -(a*(S.card:ℝ))^2/(2*(α⁻¹*((S.card:ℝ)*B))) :=
        by simpa only [neg_div] using neg_le_neg hQ
      _ = _ := by
        field_simp [hα.ne', hs.ne', hB.ne']
  calc
    _ ≤ μ.real (⋃ ε : S → Bool,
      {x | a*(S.card:ℝ)≤⟪signedColumnSum A S ε,x⟫_ℝ}) :=
      measureReal_mono (largeColumnPhases_subset_iUnion A S a)
    _ ≤ ∑ ε : S → Bool, μ.real {x | a*(S.card:ℝ)≤⟪signedColumnSum A S ε,x⟫_ℝ} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : S → Bool, Real.exp (-α*a^2*(S.card:ℝ)/(2*B)) :=
      Finset.sum_le_sum (fun ε _ => hTail ε)
    _ = _ := by simp [Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow]

end HadamardCount.PartialHadamard
