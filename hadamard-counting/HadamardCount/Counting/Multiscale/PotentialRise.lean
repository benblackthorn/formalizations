/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.LargestMinimizer

/-!
# Minimum potential, potential rise and the two-scale telescope

Steps 1 and 2 of the proof of Theorem 3.1, and the scales and thresholds of
Step 4. For a lattice `L ≤ ℤⁿ` and a row `x`: the minimum potential `Φ_R(L)`, the
potential rise `d_R(x | L)` and the rank drop `k_R(x | L)`. The potential rise does
not increase when anchors are added (monotonicity (i), `potentialRise_anti_anchor`) and does
not decrease as the scale grows (monotonicity (ii), `potentialRise_mono_scale`). Along a chain
of anchors, the differences of the potential rises at scales `2R` and `R` sum to at
most `n log 2` (the telescope (3.3), `sum_potentialRise_diff_le`). The dyadic scales are
`R_j = 2^{j+1}`, and for `n ≥ 2` the thresholds `w_j` lie in `[log n / 20, log n / 10)`.
-/

public section

namespace HadamardCount.Multiscale

open Module Real Matrix
open ReverseMinkowski
open Submission.QuotientLattice
open SingleScale
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace HadamardCount.SingleScale

section PotentialRise

/-- The minimum potential `Φ_R(L) = P_R(U_R(L))` of a lattice `L ≤ ℤⁿ`, for `R > 1`. -/
@[expose]
noncomputable def minPotential {n : ℕ} (R : ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hR : 1 < R) (hL : L ≤ ZVec n) : ℝ :=
  @potential n R (largestMinimizer R L) (largestMinimizer_discrete hR hL)

/-- The rank `dim U_R(L)` of the largest minimizer. -/
@[expose]
noncomputable def largestMinimizerRank {n : ℕ} (R : ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℕ :=
  Module.finrank ℤ (largestMinimizer R L)

/-- The potential rise `d_R(x | L) = Φ_R(L ∩ x⊥) - Φ_R(L)` of the row `x`. -/
@[expose]
noncomputable def potentialRise {n : ℕ} (R : ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (x : Fin n → ℤ)
    (hR : 1 < R) (hL : L ≤ ZVec n) : ℝ :=
  minPotential R (stepLattice L x) hR (le_trans (L_step_le L x) hL) - minPotential R L hR hL

/-- The rank drop `k_R(x | L) = dim U_R(L) - dim U_R(L ∩ x⊥)` of the row `x`. -/
@[expose]
noncomputable def rankDrop {n : ℕ} (R : ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (x : Fin n → ℤ) : ℕ :=
  largestMinimizerRank R L - largestMinimizerRank R (stepLattice L x)

/-- The dyadic scale `R_j = 2^{j+1}`. -/
@[expose]
noncomputable def dyadicR (j : ℕ) : ℝ := (2 : ℝ) ^ (j + 1)

theorem dyadicR_gt_one (j : ℕ) : 1 < dyadicR j := by
  unfold dyadicR
  have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem dyadicR_succ (j : ℕ) : dyadicR (j + 1) = 2 * dyadicR j := by
  unfold dyadicR
  ring

/-- The threshold `w_j = log n / 20 + (log n / 100) ∑_{u=1}^{j} 2^{-u/2}` of stage `j`. -/
@[expose]
noncomputable def wThresh (n j : ℕ) : ℝ :=
  Real.log (n : ℝ) / 20 +
    (Real.log (n : ℝ) / 100) * ∑ u ∈ Finset.range j, (Real.sqrt 2)⁻¹ ^ (u + 1)

theorem minPotential_eq_of_eq {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL₁ : L₁ ≤ ZVec n) (hL₂ :
      L₂ ≤ ZVec n)
    (h : L₁ = L₂) :
    minPotential R L₁ hR hL₁ = minPotential R L₂ hR hL₂ := by
  subst h
  rfl

theorem potentialRise_eq_of_eq {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL₁ : L₁ ≤ ZVec n) (hL₂ :
      L₂ ≤ ZVec n)
    (h : L₁ = L₂) (x : Fin n → ℤ) :
    potentialRise R L₁ x hR hL₁ = potentialRise R L₂ x hR hL₂ := by
  subst h
  rfl

theorem minPotential_le_zero {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) :
    minPotential R L hR hL ≤ 0 := by
  have : DiscreteTopology (largestMinimizer R L) := largestMinimizer_discrete hR hL
  have : DiscreteTopology (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := ⊥) bot_le
  have hp : Primitive (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) L := by
    intro x
    simp [realSpan]
    intro h0
    rw [h0]
    exact Submodule.zero_mem _
  have hmin := largestMinimizer_min hR hL (bot_le : (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) ≤
    L) hp
  have hbot : @potential n R ⊥ inferInstance = 0 := by
    convert @potential_bot n R
  unfold minPotential
  linarith

theorem minPotential_ge_neg_n_log {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) :
    -(n : ℝ) * Real.log R ≤ minPotential R L hR hL := by
  have : DiscreteTopology (largestMinimizer R L) := largestMinimizer_discrete hR hL
  unfold minPotential
  exact potential_ge_neg_n_log hR (largestMinimizer R L) (le_trans (largestMinimizer_le hR hL) hL)

theorem largestMinimizerRank_le_n {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) :
    largestMinimizerRank R L ≤ n :=
  finrank_le_of_le_ZVec (largestMinimizer R L) (le_trans (largestMinimizer_le hR hL) hL)

theorem largestMinimizerRank_step_le {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) (x : Fin n → ℤ) :
    largestMinimizerRank R (stepLattice L x) ≤ largestMinimizerRank R L := by
  have : DiscreteTopology (largestMinimizer R (stepLattice L x)) :=
    largestMinimizer_discrete hR (le_trans (L_step_le L x) hL)
  have : DiscreteTopology (largestMinimizer R L) := largestMinimizer_discrete hR hL
  have hle : largestMinimizer R (stepLattice L x) ≤ largestMinimizer R L :=
    (largestMinimizer_le_of_primitive hR hL (L_step_le L x) (primitive_L_step L x)).1
  have : Module.Free ℤ (largestMinimizer R (stepLattice L x)) :=
    instModuleFree_of_discrete_submodule _
  have : Module.Finite ℤ (largestMinimizer R (stepLattice L x)) :=
    instModuleFinite_of_discrete_submodule _
  have : Module.Free ℤ (largestMinimizer R L) := instModuleFree_of_discrete_submodule _
  have : Module.Finite ℤ (largestMinimizer R L) := instModuleFinite_of_discrete_submodule _
  exact Submission.QuotientLattice.finrank_le_of_le hle

theorem potentialRise_nonneg {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) (x : Fin n → ℤ) :
    0 ≤ potentialRise R L x hR hL := by
  have : DiscreteTopology (largestMinimizer R (stepLattice L x)) :=
    largestMinimizer_discrete hR (le_trans (L_step_le L x) hL)
  have : DiscreteTopology (largestMinimizer R L) := largestMinimizer_discrete hR hL
  have hle := (largestMinimizer_le_of_primitive hR hL (L_step_le L x) (primitive_L_step L x)).2
  unfold potentialRise minPotential
  linarith

theorem L_W_primitive_of_subset {n : ℕ} {a₁ a₂ : List (Fin n → ℤ)}
    (hsub : ∀ x ∈ a₁, x ∈ a₂) :
    anchorLattice a₂ ≤ anchorLattice a₁ ∧ Primitive (anchorLattice a₂) (anchorLattice a₁) := by
  have hle : anchorLattice a₂ ≤ anchorLattice a₁ := by
    intro v hv
    refine ⟨?_, hv.2⟩
    change v ∈ (anchorSubspace a₁)ᗮ
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [anchorSubspace, Submodule.mem_span_range_iff_exists_fun] at hu
    rcases hu with ⟨c, rfl⟩
    rw [sum_inner]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [real_inner_smul_left]
    have hi_mem : a₁[i.val] ∈ a₂ := hsub _ (List.getElem_mem i.isLt)
    rcases List.mem_iff_getElem.1 hi_mem with ⟨k, hk, hget⟩
    have hmem2 : rowVec (a₁[i.val]) ∈ anchorSubspace a₂ := by
      refine Submodule.subset_span ⟨⟨k, hk⟩, ?_⟩
      simp [hget]
    have horth : ⟪rowVec (a₁[i]), v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal (anchorSubspace a₂) v).1 hv.1 _ hmem2
    rw [horth, mul_zero]
  refine ⟨hle, ?_⟩
  intro v
  constructor
  · intro hv
    exact ⟨hle hv, mem_realSpan hv⟩
  · rintro ⟨hv1, hvSpan⟩
    have hspan_le : realSpan (anchorLattice a₂) ≤ (anchorSubspace a₂)ᗮ := by
      rw [realSpan, Submodule.span_le]
      intro y hy
      exact hy.1
    exact ⟨hspan_le hvSpan, hv1.2⟩

/-- Monotonicity (i): the potential rise of a row does not increase when the lattice
passes to a saturated sublattice `L₂ ≤ L₁`, as it does when anchors are added. -/
theorem potentialRise_anti_anchor {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hL₁ : L₁ ≤ ZVec n) (h₂₁ : L₂ ≤ L₁) (hp₂₁ : Primitive L₂ L₁)
    (x : Fin n → ℤ) :
    potentialRise R L₂ x hR (le_trans h₂₁ hL₁) ≤ potentialRise R L₁ x hR hL₁ := by
  classical
  have hL₂ : L₂ ≤ ZVec n := le_trans h₂₁ hL₁
  let L₁' := stepLattice L₁ x
  let L₂' := stepLattice L₂ x
  have hL₁' : L₁' ≤ ZVec n := le_trans (L_step_le L₁ x) hL₁
  have hL₂' : L₂' ≤ ZVec n := le_trans (L_step_le L₂ x) hL₂
  let U₁' := largestMinimizer R L₁'
  let U₂ := largestMinimizer R L₂
  have : DiscreteTopology L₁ :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L₁) hL₁
  have : DiscreteTopology U₁' := largestMinimizer_discrete hR hL₁'
  have : DiscreteTopology U₂ := largestMinimizer_discrete hR hL₂
  have hU₁'_L₁ : U₁' ≤ L₁ := le_trans (largestMinimizer_le hR hL₁') (L_step_le L₁ x)
  have hU₂_L₁ : U₂ ≤ L₁ := le_trans (largestMinimizer_le hR hL₂) h₂₁
  have hpU₁'_L₁ : Primitive U₁' L₁ :=
    primitive_trans (largestMinimizer_primitive hR hL₁') (primitive_L_step L₁ x)
  have hpU₂_L₁ : Primitive U₂ L₁ :=
    primitive_trans (largestMinimizer_primitive hR hL₂) hp₂₁
  let I := U₁' ⊓ U₂
  let S := Submission.Filtration.primitiveClosure L₁ (U₁' ⊔ U₂)
  have : DiscreteTopology I :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := U₁') (ℒ' := I) inf_le_left
  have : DiscreteTopology S :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L₁) (ℒ' := S) inf_le_left
  rcases potential_submodular R L₁ hU₁'_L₁ hU₂_L₁ hpU₁'_L₁ hpU₂_L₁ with ⟨_,
    hpS_L₁, hsub⟩
  have hI_L₂' : I ≤ L₂' := by
    intro v hv
    have hvU₁' : v ∈ U₁' := hv.1
    have hvU₂ : v ∈ U₂ := hv.2
    have hvL₂ : v ∈ L₂ := (largestMinimizer_le hR hL₂) hvU₂
    have hvL₁' : v ∈ L₁' := (largestMinimizer_le hR hL₁') hvU₁'
    exact ⟨hvL₂, hvL₁'.2⟩
  have hpI_L₂' : Primitive I L₂' := by
    intro v
    constructor
    · intro hv
      exact ⟨hI_L₂' hv, mem_realSpan hv⟩
    · rintro ⟨hvL₂', hvSpanI⟩
      have hvL₁' : v ∈ L₁' := ⟨h₂₁ hvL₂'.1, hvL₂'.2⟩
      have hvSpan₁' : v ∈ realSpan U₁' :=
        Submission.Uncrossing.realSpan_mono (inf_le_left : I ≤ U₁') hvSpanI
      have hvSpan₂ : v ∈ realSpan U₂ :=
        Submission.Uncrossing.realSpan_mono (inf_le_right : I ≤ U₂) hvSpanI
      exact ⟨(largestMinimizer_primitive hR hL₁' v).mpr ⟨hvL₁', hvSpan₁'⟩,
             (largestMinimizer_primitive hR hL₂ v).mpr ⟨hvL₂'.1, hvSpan₂⟩⟩
  have : DiscreteTopology (largestMinimizer R L₂') := largestMinimizer_discrete hR hL₂'
  have : DiscreteTopology (largestMinimizer R L₁) := largestMinimizer_discrete hR hL₁
  have h1 : minPotential R L₂' hR hL₂' ≤ potential R I :=
    largestMinimizer_min hR hL₂' hI_L₂' hpI_L₂'
  have h2 : minPotential R L₁ hR hL₁ ≤ potential R S :=
    largestMinimizer_min (M := S) hR hL₁ (inf_le_left : S ≤ L₁) hpS_L₁
  unfold potentialRise minPotential at h1 h2 ⊢
  linarith

/-- Monotonicity (ii): the potential rise of a row does not decrease as the scale grows
from `R₁` to `R₂`. -/
theorem potentialRise_mono_scale {n : ℕ} {R₁ R₂ : ℝ} (hR₁ : 1 < R₁) (hR₁₂ : R₁ ≤ R₂)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n)
    (x : Fin n → ℤ) :
    potentialRise R₁ L x hR₁ hL ≤ potentialRise R₂ L x (lt_of_lt_of_le hR₁ hR₁₂) hL := by
  classical
  have hR₂ : 1 < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  let L' := stepLattice L x
  have hL' : L' ≤ ZVec n := le_trans (L_step_le L x) hL
  let U₁ := largestMinimizer R₁ L
  let U₂' := largestMinimizer R₂ L'
  have : DiscreteTopology L :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L) hL
  have : DiscreteTopology U₁ := largestMinimizer_discrete hR₁ hL
  have : DiscreteTopology U₂' := largestMinimizer_discrete hR₂ hL'
  have hU₁_L : U₁ ≤ L := largestMinimizer_le hR₁ hL
  have hU₂'_L' : U₂' ≤ L' := largestMinimizer_le hR₂ hL'
  have hU₂'_L : U₂' ≤ L := le_trans hU₂'_L' (L_step_le L x)
  have hpU₁_L : Primitive U₁ L := largestMinimizer_primitive hR₁ hL
  have hpU₂'_L' : Primitive U₂' L' := largestMinimizer_primitive hR₂ hL'
  have hpU₂'_L : Primitive U₂' L := primitive_trans hpU₂'_L' (primitive_L_step L x)
  let I := U₁ ⊓ U₂'
  let S := Submission.Filtration.primitiveClosure L (U₁ ⊔ U₂')
  have : DiscreteTopology I :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := U₁) (ℒ' := I) inf_le_left
  have : DiscreteTopology S :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := S) inf_le_left
  have hI_L' : I ≤ L' := le_trans inf_le_right hU₂'_L'
  have hpI_L' : Primitive I L' :=
    primitive_trans (Submission.Uncrossing.inter_primitive_right hpU₁_L hU₂'_L) hpU₂'_L'
  have hpS_L : Primitive S L := Submission.Filtration.closure_primitive (sup_le hU₁_L hU₂'_L)
  have : DiscreteTopology (largestMinimizer R₁ L') := largestMinimizer_discrete hR₁ hL'
  have : DiscreteTopology (largestMinimizer R₂ L) := largestMinimizer_discrete hR₂ hL
  have hmin1 : minPotential R₁ L' hR₁ hL' ≤ potential R₁ I :=
    largestMinimizer_min hR₁ hL' hI_L' hpI_L'
  have hmin2 : minPotential R₂ L hR₂ hL ≤ potential R₂ S :=
    largestMinimizer_min (M := S) hR₂ hL (inf_le_left : S ≤ L) hpS_L
  obtain ⟨hlog_det_le, hrank_eq⟩ :=
    uncrossing_log_det_rank L hU₁_L hU₂'_L hpU₁_L hpU₂'_L
  have hrank_I_le : (Module.finrank ℤ I : ℝ) ≤ (Module.finrank ℤ U₁ : ℝ) := by
    have : Module.Free ℤ I := instModuleFree_of_discrete_submodule I
    have : Module.Finite ℤ I := instModuleFinite_of_discrete_submodule I
    have : Module.Free ℤ U₁ := instModuleFree_of_discrete_submodule U₁
    have : Module.Finite ℤ U₁ := instModuleFinite_of_discrete_submodule U₁
    exact_mod_cast Submission.QuotientLattice.finrank_le_of_le (inf_le_left : I ≤ U₁)
  have hlog_R_le : Real.log R₁ ≤ Real.log R₂ :=
    Real.log_le_log (lt_trans zero_lt_one hR₁) hR₁₂
  have hcross_nonpos : ((Module.finrank ℤ U₁ : ℝ) - (Module.finrank ℤ I : ℝ)) *
      (Real.log R₁ - Real.log R₂) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrank_I_le) (sub_nonpos.mpr hlog_R_le)
  have hpot_sum : potential R₁ I + potential R₂ S ≤
    potential R₁ U₁ + potential R₂ U₂' := by
    unfold potential
    have hS_eq : (Module.finrank ℤ S : ℝ) =
        (Module.finrank ℤ U₁ : ℝ) + (Module.finrank ℤ U₂' : ℝ) - (Module.finrank ℤ I
          : ℝ) := by
      linarith
    rw [hS_eq]
    nlinarith [hlog_det_le, hcross_nonpos]
  unfold potentialRise minPotential at hmin1 hmin2 ⊢
  linarith

theorem minPotential_double_bounds {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) :
    -(n : ℝ) * Real.log 2 ≤ minPotential (2 * R) L (by linarith) hL - minPotential R L hR hL ∧
      minPotential (2 * R) L (by linarith) hL - minPotential R L hR hL ≤ 0 := by
  have h2R : 1 < 2 * R := by linarith
  have : DiscreteTopology (largestMinimizer R L) := largestMinimizer_discrete hR hL
  have : DiscreteTopology (largestMinimizer (2 * R) L) := largestMinimizer_discrete h2R hL
  have hmin1 := largestMinimizer_min hR hL (largestMinimizer_le h2R hL)
    (largestMinimizer_primitive h2R hL)
  have hmin2 := largestMinimizer_min h2R hL (largestMinimizer_le hR hL)
    (largestMinimizer_primitive hR hL)
  have hlog2 : Real.log (2 * R) = Real.log 2 + Real.log R :=
    Real.log_mul (by norm_num) (lt_trans zero_lt_one hR).ne'
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hub : minPotential (2 * R) L h2R hL - minPotential R L hR hL ≤ 0 := by
    have hpot_le : potential (2 * R) (largestMinimizer R L) ≤
      potential R (largestMinimizer R L) := by
      unfold potential
      rw [hlog2]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℤ (largestMinimizer R L))]
    unfold minPotential
    linarith
  have hlb : -(n : ℝ) * Real.log 2 ≤ minPotential (2 * R) L h2R hL - minPotential R L hR hL := by
    have hpot_ge : potential R (largestMinimizer (2 * R) L) - (n : ℝ) * Real.log 2 ≤
        potential (2 * R) (largestMinimizer (2 * R) L) := by
      have hrk2' : (Module.finrank ℤ (largestMinimizer (2 * R) L) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast largestMinimizerRank_le_n h2R hL
      unfold potential
      rw [hlog2]
      nlinarith
    unfold minPotential
    linarith
  exact ⟨hlb, hub⟩

/-- The vectors of `L₀` orthogonal to every row of `xs`, cut down one row at a time. -/
@[expose]
noncomputable def stepChain {n : ℕ} (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (xs : List (Fin n → ℤ)) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  xs.foldl stepLattice L₀

theorem stepChain_le {n : ℕ} {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL₀ :
    L₀ ≤ ZVec n) :
    ∀ xs : List (Fin n → ℤ), stepChain L₀ xs ≤ ZVec n := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => exact hL₀
  | append_singleton l x ih =>
    unfold stepChain at ih ⊢
    rw [List.foldl_append]
    exact le_trans (L_step_le _ x) ih

theorem stepChain_append_singleton {n : ℕ} (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (l : List (Fin n → ℤ)) (x : Fin n → ℤ) :
    stepChain L₀ (l ++ [x]) = stepLattice (stepChain L₀ l) x := by
  unfold stepChain
  rw [List.foldl_append]
  rfl

/-- The two-scale telescope (3.3): along a chain of rows, the differences of the
potential rises at scales `2R` and `R` sum to at most `n log 2`. -/
theorem sum_potentialRise_diff_le {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL₀ : L₀ ≤ ZVec n)
    (xs : List (Fin n → ℤ)) :
    (∑ j : Fin xs.length,
      (potentialRise (2 * R) (stepChain L₀ (xs.take j.val)) (xs[j]) (by linarith)
          (stepChain_le hL₀ _) -
        potentialRise R (stepChain L₀ (xs.take j.val)) (xs[j]) hR (stepChain_le hL₀ _))) ≤
      (n : ℝ) * Real.log 2 := by
  have h2R : 1 < 2 * R := by linarith
  have htel : ∀ m : ℕ, (hm : m ≤ xs.length) →
      (∑ j : Fin m,
        (potentialRise (2 * R) (stepChain L₀ (xs.take j.val)) (xs[j.val]'(by omega)) h2R
          (stepChain_le hL₀ _) -
          potentialRise R (stepChain L₀ (xs.take j.val))
            (xs[j.val]'(by omega)) hR (stepChain_le hL₀ _))) =
        (minPotential (2 * R) (stepChain L₀ (xs.take m)) h2R (stepChain_le hL₀ _) -
          minPotential R (stepChain L₀ (xs.take m)) hR (stepChain_le hL₀ _)) -
        (minPotential (2 * R) L₀ h2R hL₀ - minPotential R L₀ hR hL₀) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [stepChain]
    | succ m ih =>
      intro hm
      have htake : xs.take (m + 1) = xs.take m ++ [xs[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hchain_succ : stepChain L₀ (xs.take (m + 1)) =
          stepLattice (stepChain L₀ (xs.take m)) (xs[m]'(by omega)) := by
        rw [htake, stepChain_append_singleton]
      rw [Fin.sum_univ_castSucc]
      have ih' := ih (by omega)
      have hcast : (∑ i : Fin m,
          (potentialRise (2 * R) (stepChain L₀ (xs.take (Fin.castSucc i).val))
            (xs[(Fin.castSucc i).val]'(by omega))
              h2R (stepChain_le hL₀ _) -
            potentialRise R (stepChain L₀ (xs.take (Fin.castSucc i).val))
              (xs[(Fin.castSucc i).val]'(by omega))
              hR (stepChain_le hL₀ _))) =
          (minPotential (2 * R) (stepChain L₀ (xs.take m)) h2R (stepChain_le hL₀ _) -
            minPotential R (stepChain L₀ (xs.take m)) hR (stepChain_le hL₀ _)) -
          (minPotential (2 * R) L₀ h2R hL₀ - minPotential R L₀ hR hL₀) := by
        simpa only [Fin.val_castSucc] using ih'
      rw [hcast]
      have hphi1 := minPotential_eq_of_eq h2R (stepChain_le hL₀ (xs.take (m + 1)))
        (le_trans (L_step_le _ _) (stepChain_le hL₀ (xs.take m))) hchain_succ
      have hphi2 := minPotential_eq_of_eq hR (stepChain_le hL₀ (xs.take (m + 1)))
        (le_trans (L_step_le _ _) (stepChain_le hL₀ (xs.take m))) hchain_succ
      unfold potentialRise
      simp only [Fin.val_last]
      linarith
  have htel_full := htel xs.length le_rfl
  have htake_all : xs.take xs.length = xs := List.take_length
  have hphi_full1 := minPotential_eq_of_eq h2R (stepChain_le hL₀ (xs.take xs.length))
    (stepChain_le hL₀ xs) (congrArg (stepChain L₀) htake_all)
  have hphi_full2 := minPotential_eq_of_eq hR (stepChain_le hL₀ (xs.take xs.length))
    (stepChain_le hL₀ xs) (congrArg (stepChain L₀) htake_all)
  have heq_sum : (∑ j : Fin xs.length,
      (potentialRise (2 * R) (stepChain L₀ (xs.take j.val)) (xs[j]) h2R (stepChain_le hL₀ _) -
        potentialRise R (stepChain L₀ (xs.take j.val)) (xs[j]) hR (stepChain_le hL₀ _))) =
      (minPotential (2 * R) (stepChain L₀ xs) h2R (stepChain_le hL₀ xs) -
          minPotential R (stepChain L₀ xs) hR (stepChain_le hL₀ xs)) -
        (minPotential (2 * R) L₀ h2R hL₀ - minPotential R L₀ hR hL₀) := by
    calc
      (∑ j : Fin xs.length,
          (potentialRise (2 * R) (stepChain L₀ (xs.take j.val)) (xs[j]) h2R (stepChain_le hL₀ _) -
            potentialRise R (stepChain L₀ (xs.take j.val)) (xs[j]) hR (stepChain_le hL₀ _)))
          = ∑ j : Fin xs.length,
              (potentialRise (2 * R) (stepChain L₀ (xs.take j.val))
                (xs[j.val]'j.isLt) h2R (stepChain_le hL₀ _) -
                potentialRise R (stepChain L₀ (xs.take j.val))
                  (xs[j.val]'j.isLt) hR (stepChain_le hL₀ _)) := rfl
      _ = (minPotential (2 * R) (stepChain L₀ (xs.take xs.length)) h2R (stepChain_le hL₀ _) -
            minPotential R (stepChain L₀ (xs.take xs.length)) hR (stepChain_le hL₀ _)) -
          (minPotential (2 * R) L₀ h2R hL₀ - minPotential R L₀ hR hL₀) := htel_full
      _ = (minPotential (2 * R) (stepChain L₀ xs) h2R (stepChain_le hL₀ xs) -
            minPotential R (stepChain L₀ xs) hR (stepChain_le hL₀ xs)) -
          (minPotential (2 * R) L₀ h2R hL₀ - minPotential R L₀ hR hL₀) := by linarith
  rw [heq_sum]
  have hb1 := minPotential_double_bounds hR (stepChain_le hL₀ xs)
  have hb0 := minPotential_double_bounds hR hL₀
  linarith [hb1.2, hb0.1]

theorem wThresh_diff (n j : ℕ) :
    wThresh n (j + 1) - wThresh n j =
      (Real.log (n : ℝ) / 100) * (Real.sqrt 2)⁻¹ ^ (j + 1) := by
  unfold wThresh
  rw [Finset.sum_range_succ]
  ring

theorem wThresh_ge_log_div_twenty {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    Real.log (n : ℝ) / 20 ≤ wThresh n j := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  unfold wThresh
  have hsum : 0 ≤ ∑ i ∈ Finset.range j, (Real.sqrt 2)⁻¹ ^ (i + 1) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  linarith [mul_nonneg (by linarith : 0 ≤ Real.log (n : ℝ) / 100) hsum]

private theorem geom_sum_le_four (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 3 / 4) (m : ℕ) :
    (∑ j ∈ Finset.range m, r ^ j) ≤ 4 := by
  have htel : (1 - r) * (∑ j ∈ Finset.range m, r ^ j) = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hr_nn : 0 ≤ r ^ m := pow_nonneg hr0 m
  have h1r : 1 / 4 < 1 - r := by linarith
  nlinarith

theorem wThresh_lt_log_div_ten {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    wThresh n j < Real.log (n : ℝ) / 10 := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 3 / 4 := by
    have hsq : (4 : ℝ) / 3 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    calc
      r = (Real.sqrt 2)⁻¹ := rfl
      _ < ((4 : ℝ) / 3)⁻¹ :=
        (inv_lt_inv₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).mpr hsq
      _ = 3 / 4 := by norm_num
  have hgeom : (∑ i ∈ Finset.range j, r ^ (i + 1)) < 5 := by
    have hsum_eq : (∑ i ∈ Finset.range j, r ^ (i + 1)) = r * ∑ i ∈ Finset.range j, r ^ i :=
      by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hle4 := geom_sum_le_four r hr_nonneg hr_lt j
    rw [hsum_eq]
    nlinarith
  unfold wThresh
  change Real.log (n : ℝ) / 20 + (Real.log (n : ℝ) / 100) * ∑ i ∈ Finset.range j,
    r ^ (i + 1) <
    Real.log (n : ℝ) / 10
  nlinarith

theorem weighted_geom_sum_le (T : ℕ) :
    (∑ t ∈ Finset.range T, ((t : ℝ) + 3) * (Real.sqrt 2)⁻¹ ^ (t + 1)) ≤ 25 := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 3 / 4 := by
    have hsq : (4 : ℝ) / 3 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    calc
      r = (Real.sqrt 2)⁻¹ := rfl
      _ < ((4 : ℝ) / 3)⁻¹ :=
        (inv_lt_inv₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).mpr hsq
      _ = 3 / 4 := by norm_num
  have hgeom_le : (∑ t ∈ Finset.range T, r ^ t) ≤ 4 :=
    geom_sum_le_four r hr_nonneg hr_lt T
  have h1_sum : (1 - r) * (∑ t ∈ Finset.range T, ((t : ℝ) + 1) * r ^ t) ≤
      ∑ t ∈ Finset.range T, r ^ t := by
    have hdiff : (∑ t ∈ Finset.range T, ((t : ℝ) + 1) * r ^ t) -
        r * (∑ t ∈ Finset.range T, ((t : ℝ) + 1) * r ^ t) =
        (∑ t ∈ Finset.range T, r ^ t) - ((T : ℝ) * r ^ T) := by
      clear hgeom_le
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ (a := r) T]
        push_cast
        linarith
    have hT_nn : 0 ≤ (T : ℝ) * r ^ T := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_nonneg _)
    nlinarith
  have hsum_t1 : (∑ t ∈ Finset.range T, ((t : ℝ) + 1) * r ^ t) ≤ 16 := by
    nlinarith
  have hsplit : (∑ t ∈ Finset.range T, ((t : ℝ) + 3) * r ^ (t + 1)) =
      r * ((∑ t ∈ Finset.range T, ((t : ℝ) + 1) * r ^ t) + 2 * ∑ t ∈ Finset.range T,
        r ^ t) := by
    rw [mul_add, Finset.mul_sum, mul_left_comm, ← mul_assoc, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    ring
  rw [hsplit]
  nlinarith

end PotentialRise

end HadamardCount.Multiscale
