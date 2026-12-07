/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.DualInSpan
public import HadamardCount.Statements.LatticePoints
import HadamardCount.LatticePoints.Gaussian.TranslateInSubspace
import HadamardCount.LatticePoints.Gaussian.LatticeCover
import Submission.Filtration
import HadamardCount.LatticePoints.Gaussian.GramCovolume
import HadamardCount.LatticePoints.Gaussian.LatticeInSubspace

/-!
# Lattice points and short vectors of weakly stable lattices

The two lattice estimates of the Lean proof of Theorem 3.1. Assume `A > 0`, `N, D, h ≥ 1`,
weak stability of `D⁻¹ L`, and `rank L ≤ h N`. A closed ball of radius at most `A √N`
meets a translate of `L` in at most
`exp((1 + (10 + 128π / log 2) A) (√h N / D) log(3 √h D))` points
(`ambient_translate_ball_scaled_log_of_smul_stable`); this estimate takes the place of
Corollary 2.4. If the dual in the real span of `L` is weakly stable, the covering radius
in that span is at most `16 √rank` (`cover_sq_of_dualInSpan_stable`). A weakly stable
lattice of rank `k` has `k` linearly independent vectors of norm at most `33 det √k`
(`exists_independent_short_vectors`); these take the place of the Gaussian
tail in Step 3.
-/

public section

namespace HadamardCount.Multiscale

open Module Real Matrix
open ReverseMinkowski
open Submission.QuotientLattice
open LatticePoints
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace HadamardCount.LatticePoints

section StableLatticeDeterminants

/-- For vectors `u₁, …, u_j` of `L` with positive Gram determinant, the squared covolume of
their integer span is the Gram determinant `det (uᵢ · uₖ)`. -/
theorem det_subspan_sq_eq_gram_det {n j : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (u : Fin j → EuclideanSpace ℝ (Fin n)) (hu : ∀ i, u i ∈ L)
    (hpos : 0 < (Matrix.gram ℝ u).det) :
    let M : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℤ (Set.range u)
    have : M ≤ L := Submodule.span_le.mpr (Set.range_subset_iff.mpr hu)
    have : DiscreteTopology M :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) this
    (ReverseMinkowski.determinant M) ^ 2 = (Matrix.gram ℝ u).det := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let M : Submodule ℤ E := Submodule.span ℤ (Set.range u)
  have hML : M ≤ L := Submodule.span_le.mpr (Set.range_subset_iff.mpr hu)
  have : DiscreteTopology M :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hML
  have : Module.Free ℤ M := instModuleFree_of_discrete_submodule M
  have : Module.Finite ℤ M := instModuleFinite_of_discrete_submodule M
  have hliR : LinearIndependent ℝ u := basis_independent_of_det_pos u hpos
  have hliZ : LinearIndependent ℤ u := hliR.restrict_scalars' ℤ
  rcases Submission.Uncrossing.basis_of_ambient (M := M) u le_rfl
    (fun i => Submodule.subset_span ⟨i, rfl⟩) hliZ with ⟨β, hβ⟩
  have hgram : Matrix.gram ℝ (fun i : Fin j => ((β i : M) : E)) = Matrix.gram ℝ u := by
    ext a b
    simp [Matrix.gram, hβ]
  have hdet := Submission.Uncrossing.det_eq_sqrt_gram_any_basis (L := M) β
  rw [hgram] at hdet
  dsimp only
  rw [hdet, Real.sq_sqrt hpos.le]

/-- If `D⁻¹ L` is weakly stable, then `L` is `D`-weakly stable in Gram form
(`WeaklyStableGram D L`): any `k` independent vectors of `L` have Gram determinant at
least `D^{2k}`. -/
theorem weaklyStableGram_of_smul_subdet {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    {D : ℝ} (hD : 0 < D)
    (hstab : ∀ M (_hM : M ≤ smulLattice D⁻¹ L) [DiscreteTopology M],
      1 ≤ ReverseMinkowski.determinant M) :
    WeaklyStableGram D L := by
  classical
  refine ⟨hD, fun j u hu hpos => ?_⟩
  rw [Nat.mul_comm 2 j, pow_mul]
  let E := EuclideanSpace ℝ (Fin n)
  let M : Submodule ℤ E := Submodule.span ℤ (Set.range u)
  have hML : M ≤ L := Submodule.span_le.mpr (Set.range_subset_iff.mpr hu)
  have : DiscreteTopology M :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hML
  have : Module.Free ℤ M := instModuleFree_of_discrete_submodule M
  have : Module.Finite ℤ M := instModuleFinite_of_discrete_submodule M
  have hliZ : LinearIndependent ℤ u := (basis_independent_of_det_pos u hpos).restrict_scalars' ℤ
  rcases Submission.Uncrossing.basis_of_ambient (M := M) u le_rfl
    (fun i => Submodule.subset_span ⟨i, rfl⟩) hliZ with ⟨β, _⟩
  have hfinM : Module.finrank ℤ M = j := by
    simpa using Module.finrank_eq_card_basis β
  let N := smulLattice D⁻¹ M
  have hNL : N ≤ smulLattice D⁻¹ L := Submission.Filtration.smulLattice_mono D⁻¹ hML
  have : DiscreteTopology N := Submission.Filtration.discrete_smulLattice_inst D⁻¹ M
  have hdetN_ge : 1 ≤ ReverseMinkowski.determinant N := hstab N hNL
  have hdetN_eq : ReverseMinkowski.determinant N =
      (D⁻¹) ^ (Module.finrank ℤ M) * ReverseMinkowski.determinant M :=
    Submission.Filtration.det_smulLattice_pos D⁻¹ (inv_pos.mpr hD) M
  rw [hdetN_eq, hfinM] at hdetN_ge
  have hDj_le : D ^ j ≤ ReverseMinkowski.determinant M := by
    have hmul := mul_le_mul_of_nonneg_left hdetN_ge (pow_nonneg hD.le j)
    have hcancel : D ^ j * ((D⁻¹) ^ j * ReverseMinkowski.determinant M) =
        ReverseMinkowski.determinant M := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hD.ne', one_pow, one_mul]
    linarith
  have hsq : (D ^ j) ^ 2 ≤ (ReverseMinkowski.determinant M) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hD.le j) hDj_le 2
  have hdet_sq := det_subspan_sq_eq_gram_det L u hu hpos
  exact le_trans hsq (le_of_eq hdet_sq)

/-- Assume `A > 0`, `N, D, h ≥ 1`, weak stability of `D⁻¹ L`, and `rank L ≤ h N`.
A closed ball of radius at most
`A √N` meets the translate `x + L` in a finite set of `M` points with
`log max(1, M) ≤ (1 + (10 + 128π / log 2) A) (√h N / D) log(3 √h D)`. -/
theorem ambient_translate_ball_scaled_log_of_smul_stable {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (x c : EuclideanSpace ℝ (Fin n)) (A N D h r : ℝ)
    (hA : 0 < A) (hN : 1 ≤ N) (hD : 1 ≤ D) (hh : 1 ≤ h)
    (hstab : ∀ M (_hM : M ≤ smulLattice D⁻¹ L) [DiscreteTopology M],
      1 ≤ ReverseMinkowski.determinant M)
    (hrk : (Module.finrank ℤ L : ℝ) ≤ h * N)
    (hR : r ≤ A * Real.sqrt N) :
    ({y : EuclideanSpace ℝ (Fin n) | y - x ∈ L} ∩ Metric.closedBall c r).Finite ∧
    Real.log (max 1 (({y : EuclideanSpace ℝ (Fin n) | y - x ∈ L} ∩ Metric.closedBall c
      r).ncard : ℝ)) ≤
      (1 + (10 + 128 * Real.pi / Real.log 2) * A) *
        (Real.sqrt h * N / D) * Real.log (3 * (Real.sqrt h * D)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let V : Submodule ℝ E := realSpan L
  have hL_V : (L : Set E) ⊆ V := fun y hx => mem_realSpan hx
  have hrat : Submodule.span ℝ ((L : Set E) ∩ V) = V := by
    rw [Set.inter_eq_left.mpr hL_V]
    rfl
  rcases exists_latticeInSubspace_basis L V hrat with ⟨k, b, hb⟩
  have hk_eq : k = Module.finrank ℤ L := by
    have h1 : Module.finrank ℝ V = k := by
      simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℝ V = Module.finrank ℤ L :=
      Commons.Lattice.Discrete.finrank_span_eq_finrank n L
    omega
  have hk_bound : (k : ℝ) ≤ h * N := by
    rw [hk_eq]
    exact hrk
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hDet_L : WeaklyStableGram D L := weaklyStableGram_of_smul_subdet L hD_pos hstab
  have hDet_slice : WeaklyStableGram D (latticeInSubspace L V) := by
    refine ⟨hD_pos, fun j u hu hpos => ?_⟩
    have hu_L : ∀ i, ((u i : V) : E) ∈ L := hu
    have hgram : Matrix.gram ℝ (fun i => ((u i : V) : E)) = Matrix.gram ℝ u := by
      ext a b
      rfl
    have hpos' : 0 < (Matrix.gram ℝ (fun i => ((u i : V) : E))).det := by
      rw [hgram]
      exact hpos
    have hdet' := hDet_L.2 j (fun i => ((u i : V) : E)) hu_L hpos'
    rwa [hgram] at hdet'
  have hGeom : CovolumeLowerBound (Submodule.span ℤ (Set.range b)) D := by
    rw [hb]
    exact ((weaklyStableGram_iff_covolumeLowerBound _ _).mp hDet_slice).2
  have hset_eq : ambientTranslateBall V (Submodule.span ℤ (Set.range b)) x c r =
      {y : E | y - x ∈ L} ∩ Metric.closedBall c r := by
    rw [hb]
    unfold ambientTranslateBall
    congr 1
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvL : (v : E) ∈ L := hv
      simpa [add_sub_cancel_left] using hvL
    · intro hx
      have hxV : y - x ∈ V := mem_realSpan hx
      refine ⟨⟨y - x, hxV⟩, hx, ?_⟩
      simp [add_sub_cancel]
  refine ⟨HadamardCount.LatticePoints.translate_ball_finite L x c r, ?_⟩
  rw [← hset_eq]
  exact log_card_ambient_ball_le V b x c A N D h r hA hN hD hh hGeom hk_bound hR

/-- The case `h = 1` of `ambient_translate_ball_scaled_log_of_smul_stable`: if `D⁻¹ Λ` is
weakly stable and `rank Λ ≤ N`, a closed ball of radius at most `A √N` meets `x + Λ`
in `M` points with `log max(1, M) ≤ (1 + (10 + 128π / log 2) A) (N / D) log(3D)`. -/
theorem scaledStable_translate_ball_log {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ]
    {D : ℝ} (hD : 1 ≤ D)
    (hstab : ∀ M (_hM : M ≤ smulLattice D⁻¹ Λ) [DiscreteTopology M],
      ReverseMinkowski.determinant M ≥ 1)
    (x c : EuclideanSpace ℝ (Fin n)) (A N r : ℝ)
    (hA : 0 < A) (hN : 1 ≤ N) (hrank : (Module.finrank ℤ Λ : ℝ) ≤ N) (hR : r ≤
      A * Real.sqrt N) :
    ({y : EuclideanSpace ℝ (Fin n) | y - x ∈ Λ} ∩ Metric.closedBall c r).Finite ∧
    Real.log (max 1 (({y : EuclideanSpace ℝ (Fin n) | y - x ∈ Λ} ∩ Metric.closedBall c
      r).ncard : ℝ)) ≤
      (1 + (10 + 128 * Real.pi / Real.log 2) * A) * (N / D) * Real.log (3 * D) := by
  have hrk' : (Module.finrank ℤ Λ : ℝ) ≤ 1 * N := by simpa using hrank
  have hres := ambient_translate_ball_scaled_log_of_smul_stable Λ x c A N D 1 r
    hA hN hD le_rfl hstab hrk' hR
  simpa using hres

/-- If the dual of `L` inside its span is weakly stable, every point of the span of `L`
lies within distance `16 √(rank L)` of `L`. -/
theorem cover_sq_of_dualInSpan_stable {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (hstab : ∀ M (_hM : M ≤ HadamardCount.LatticePoints.dualInSpan L) [DiscreteTopology M],
      1 ≤ ReverseMinkowski.determinant M)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ realSpan L) :
    ∃ z : EuclideanSpace ℝ (Fin n), z ∈ L ∧
      ‖z + x‖ ^ 2 ≤ 256 * (Module.finrank ℤ L : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let V : Submodule ℝ E := realSpan L
  have hL_V : (L : Set E) ⊆ V := fun v hv => mem_realSpan hv
  have hrat : Submodule.span ℝ ((L : Set E) ∩ V) = V := by
    rw [Set.inter_eq_left.mpr hL_V]
    rfl
  have : IsZLattice ℝ (latticeInSubspace L V) := latticeInSubspace_isZLattice L V hrat
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have hweak : DualWeaklyStable (latticeInSubspace L V) := by
    intro k u hpair hpos
    let uE : Fin k → E := fun i => (u i : E)
    have hgram_eq : Matrix.gram ℝ uE = Matrix.gram ℝ u := by
      ext a b
      rfl
    have huE_dual : ∀ i, uE i ∈ HadamardCount.LatticePoints.dualInSpan L := by
      intro i
      refine (HadamardCount.LatticePoints.mem_dualInSpan_iff L (uE i)).2 ⟨(u i).2, ?_⟩
      intro y hy
      have hyV : y ∈ V := mem_realSpan hy
      rcases hpair i ⟨y, hyV⟩ hy with ⟨m, hm⟩
      exact ⟨m, hm.symm⟩
    have hposE : 0 < (Matrix.gram ℝ uE).det := by
      rw [hgram_eq]
      exact hpos
    let M : Submodule ℤ E := Submodule.span ℤ (Set.range uE)
    have hML : M ≤ HadamardCount.LatticePoints.dualInSpan L :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr huE_dual)
    have : DiscreteTopology M :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n)
        (ℒ := HadamardCount.LatticePoints.dualInSpan L) (ℒ' := M) hML
    have hdet_ge : 1 ≤ ReverseMinkowski.determinant M := hstab M hML
    have hdet_sq : (ReverseMinkowski.determinant M) ^ 2 = (Matrix.gram ℝ uE).det :=
      det_subspan_sq_eq_gram_det (HadamardCount.LatticePoints.dualInSpan L) uE huE_dual hposE
    have h1_sq : (1 : ℝ) ≤ (Matrix.gram ℝ uE).det := by
      rw [← hdet_sq]
      nlinarith [Submission.Uncrossing.det_pos (L := M)]
    rwa [← hgram_eq]
  rcases dualWeaklyStable_cover_sq (latticeInSubspace L V) hweak ⟨x, hx⟩ with ⟨zV, hzV, hnorm⟩
  have hfin_V : Module.finrank ℝ V = Module.finrank ℤ L :=
    Commons.Lattice.Discrete.finrank_span_eq_finrank n L
  refine ⟨(zV : E), hzV, ?_⟩
  have hnorm_eq : ‖(zV : E) + x‖ = ‖zV + ⟨x, hx⟩‖ := rfl
  rw [hnorm_eq]
  rw [hfin_V] at hnorm
  exact hnorm

private theorem smul_realSpan_eq {n : ℕ} (c : ℝ) (hc : c ≠ 0)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    realSpan (smulLattice c L) = realSpan L := by
  apply le_antisymm
  · rw [realSpan, Submodule.span_le]
    intro x hx
    rcases mem_smulLattice.mp hx with ⟨y, hy, rfl⟩
    exact Submodule.smul_mem _ c (mem_realSpan hy)
  · rw [realSpan, Submodule.span_le]
    intro x hx
    have hdiv : x = c⁻¹ • (c • x) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hdiv]
    exact Submodule.smul_mem _ c⁻¹ (mem_realSpan (mem_smulLattice.mpr ⟨x, hx, rfl⟩))

/-- A weakly stable lattice `M` of positive rank `k` contains `k` linearly independent
vectors of norm at most `33 det M √k`. -/
theorem exists_independent_short_vectors {n : ℕ}
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M]
    (hd : 0 < Module.finrank ℤ M)
    (hstab : ∀ M' (_hM' : M' ≤ M) [DiscreteTopology M'],
      ReverseMinkowski.determinant M' ≥ 1) :
    ∃ v : Fin (Module.finrank ℤ M) → EuclideanSpace ℝ (Fin n),
      (∀ j, v j ∈ M) ∧
      LinearIndependent ℝ v ∧
      (∀ j, ‖v j‖ ≤ 33 * ReverseMinkowski.determinant M * Real.sqrt (Module.finrank ℤ M
        : ℝ)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let d := Module.finrank ℤ M
  let Δ := ReverseMinkowski.determinant M
  have hΔ_ge : 1 ≤ Δ := hstab M le_rfl
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ_ge
  let L₀ : Submodule ℤ E := smulLattice Δ⁻¹ M
  have : DiscreteTopology L₀ := Submission.Filtration.discrete_smulLattice_inst Δ⁻¹ M
  have hfin_L₀ : Module.finrank ℤ L₀ = d :=
    Submission.Filtration.finrank_smulLattice Δ⁻¹ (inv_ne_zero hΔ_pos.ne') M
  have hspan_L₀ : realSpan L₀ = realSpan M :=
    smul_realSpan_eq Δ⁻¹ (inv_ne_zero hΔ_pos.ne') M
  have hdual_stab : ∀ N (_hN : N ≤ HadamardCount.LatticePoints.dualInSpan L₀) [DiscreteTopology N],
      1 ≤ ReverseMinkowski.determinant N := by
    intro N hN _
    by_cases hr0 : Module.finrank ℤ N = 0
    · have hbot : N = ⊥ := Submission.Filtration.eq_bot_of_finrank_zero hr0
      have hdet1 : ReverseMinkowski.determinant N = 1 :=
        (Submission.Uncrossing.det_eq_of_eq hbot).trans Submission.Filtration.det_bot
      rw [hdet1]
    · have hj_pos : 1 ≤ Module.finrank ℤ N := Nat.pos_of_ne_zero hr0
      let N₁ : Submodule ℤ E := smulLattice Δ⁻¹ N
      have hN₁_dual : N₁ ≤ HadamardCount.LatticePoints.dualInSpan M := by
        intro w hw
        rcases mem_smulLattice.mp hw with ⟨u, hu, rfl⟩
        rcases (HadamardCount.LatticePoints.mem_dualInSpan_iff L₀ u).1 (hN hu) with ⟨huSpan, huInt⟩
        refine (HadamardCount.LatticePoints.mem_dualInSpan_iff M (Δ⁻¹ • u)).2 ⟨?_, ?_⟩
        · rw [← hspan_L₀]
          exact Submodule.smul_mem _ Δ⁻¹ huSpan
        · intro y hy
          have hyL₀ : Δ⁻¹ • y ∈ L₀ := mem_smulLattice.mpr ⟨y, hy, rfl⟩
          rcases huInt (Δ⁻¹ • y) hyL₀ with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          rw [hm, real_inner_smul_left, real_inner_smul_right]
      have : DiscreteTopology N₁ := Submission.Filtration.discrete_smulLattice_inst Δ⁻¹ N
      let N₁' : Submodule ℤ E :=
        Submission.Filtration.primitiveClosure (HadamardCount.LatticePoints.dualInSpan M) N₁
      have hN₁'_le : N₁' ≤ HadamardCount.LatticePoints.dualInSpan M := inf_le_left
      have hpN₁' : Primitive N₁' (HadamardCount.LatticePoints.dualInSpan M) :=
        Submission.Filtration.closure_primitive hN₁_dual
      have : DiscreteTopology N₁' :=
        Commons.Lattice.Discrete.discreteTopology_of_le (n := n)
          (ℒ := HadamardCount.LatticePoints.dualInSpan M) (ℒ' := N₁') hN₁'_le
      rcases HadamardCount.LatticePoints.dual_coarea_det M N₁' hpN₁' with ⟨_, _, hdet_co⟩
      let K := M ⊓ (realSpan N₁')ᗮ.restrictScalars ℤ
      have : DiscreteTopology K :=
        Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := M) (ℒ' := K) inf_le_left
      have hK_ge : 1 ≤ ReverseMinkowski.determinant K := hstab K inf_le_left
      have hdet_clo : ReverseMinkowski.determinant N₁' ≤ ReverseMinkowski.determinant N₁ :=
        Submission.Filtration.det_closure_le_det hN₁_dual
      have hdet_N₁_eq : ReverseMinkowski.determinant N₁ =
          (Δ⁻¹) ^ (Module.finrank ℤ N) * ReverseMinkowski.determinant N :=
        Submission.Filtration.det_smulLattice_pos Δ⁻¹ (inv_pos.mpr hΔ_pos) N
      have h1_div_le : 1 / Δ ≤ ReverseMinkowski.determinant N₁ := by
        calc
          1 / Δ ≤ ReverseMinkowski.determinant K / Δ :=
            div_le_div_of_nonneg_right hK_ge hΔ_pos.le
          _ = ReverseMinkowski.determinant N₁' := hdet_co.symm
          _ ≤ ReverseMinkowski.determinant N₁ := hdet_clo
      have hΔ_pow : 1 ≤ Δ ^ (Module.finrank ℤ N - 1) := one_le_pow₀ hΔ_ge
      have hmul := mul_le_mul_of_nonneg_left h1_div_le (pow_nonneg hΔ_pos.le
        (Module.finrank ℤ N))
      rw [hdet_N₁_eq] at hmul
      have hleft : Δ ^ (Module.finrank ℤ N) * (1 / Δ) = Δ ^ (Module.finrank ℤ N - 1) := by
        cases hNrk : Module.finrank ℤ N with
        | zero => omega
        | succ m =>
          simp only [Nat.succ_sub_one, pow_succ]
          field_simp [hΔ_pos.ne']
      have hright : Δ ^ (Module.finrank ℤ N) * ((Δ⁻¹) ^ (Module.finrank ℤ N) *
        ReverseMinkowski.determinant N) =
          ReverseMinkowski.determinant N := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hΔ_pos.ne', one_pow, one_mul]
      linarith
  let r_cov : ℝ := 16 * Δ * Real.sqrt (d : ℝ)
  have hr_cov_nonneg : 0 ≤ r_cov := by positivity
  have hcover : ∀ x : E, x ∈ realSpan M → ∃ w : E, w ∈ M ∧ ‖w + x‖ ≤ r_cov := by
    intro x hx
    have hx' : Δ⁻¹ • x ∈ realSpan L₀ := by
      rw [hspan_L₀]
      exact Submodule.smul_mem _ Δ⁻¹ hx
    rcases cover_sq_of_dualInSpan_stable L₀ hdual_stab (Δ⁻¹ • x) hx' with ⟨z₀,
      hz₀, hsq⟩
    rcases mem_smulLattice.mp hz₀ with ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    have hsq' : ‖Δ⁻¹ • (w + x)‖ ^ 2 ≤ 256 * (d : ℝ) := by
      rw [smul_add]
      rwa [hfin_L₀] at hsq
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hΔ_pos).le, mul_pow] at hsq'
    have hsq_wx : ‖w + x‖ ^ 2 ≤ r_cov ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq' (sq_nonneg Δ)
      have hcancel : Δ ^ 2 * ((Δ⁻¹) ^ 2 * ‖w + x‖ ^ 2) = ‖w + x‖ ^ 2 := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hΔ_pos.ne', one_pow, one_mul]
      have hr2 : Δ ^ 2 * (256 * (d : ℝ)) = r_cov ^ 2 := by
        dsimp [r_cov]
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        ring
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_wx
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr_cov_nonneg] at hsqrt
  have hind_build : ∀ m : ℕ, m ≤ d →
      ∃ v : Fin m → E, (∀ i, v i ∈ M) ∧ LinearIndependent ℝ v ∧ (∀ i,
        ‖v i‖ ≤ 2 * r_cov + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨v, hvM, hv_li, hv_bd⟩
      let S : Submodule ℝ E := Submodule.span ℝ (Set.range v)
      have hS_le : S ≤ realSpan M :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => mem_realSpan (hvM i))
      have hfin_S : Module.finrank ℝ S ≤ m := by
        calc
          Module.finrank ℝ S ≤ (Set.range v).toFinset.card := finrank_span_le_card _
          _ = (Finset.univ.image v).card := by rw [Set.toFinset_range]
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = m := by simp
      have hfin_M : Module.finrank ℝ (realSpan M) = d :=
        Commons.Lattice.Discrete.finrank_span_eq_finrank n M
      have hS_lt : S < realSpan M := by
        refine lt_of_le_of_ne hS_le ?_
        intro hEq
        have hfin_eq := congrArg (fun V : Submodule ℝ E => Module.finrank ℝ V) hEq
        rw [← hfin_eq] at hfin_M
        omega
      have hex_u : ∃ u : E, u ∈ realSpan M ∧ u ∉ S := by
        by_contra hnone
        push Not at hnone
        exact hS_lt.not_ge (fun u hu => hnone u hu)
      rcases hex_u with ⟨u, huM, huS⟩
      let w_orth : E := u - S.starProjection u
      have hw_orth_mem : w_orth ∈ realSpan M :=
        Submodule.sub_mem (realSpan M) huM (hS_le (Submodule.starProjection_apply_mem S u))
      have hw_orth_S : w_orth ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal u
      have hw_orth_ne : w_orth ≠ 0 := by
        intro h0
        have hu_eq : u = S.starProjection u := sub_eq_zero.mp h0
        exact huS (hu_eq ▸ Submodule.starProjection_apply_mem S u)
      let e : E := ‖w_orth‖⁻¹ • w_orth
      have he_norm : ‖e‖ = 1 := by
        dsimp [e]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_orth_ne)]
      have he_M : e ∈ realSpan M := Submodule.smul_mem (realSpan M) _ hw_orth_mem
      have he_orth : e ∈ Sᗮ := Submodule.smul_mem Sᗮ _ hw_orth_S
      let x : E := -(r_cov + 1) • e
      have hx_M : x ∈ realSpan M := Submodule.smul_mem (realSpan M) _ he_M
      have hx_orth : x ∈ Sᗮ := Submodule.smul_mem Sᗮ _ he_orth
      have hx_norm : ‖x‖ = r_cov + 1 := by
        dsimp [x]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith), he_norm, mul_one]
      rcases hcover x hx_M with ⟨w, hwM, hw_ball⟩
      have hw_not_S : w ∉ S := by
        intro hwS
        have hpyth := norm_sq_orthogonal_add S hwS hx_orth
        have h1 : (r_cov + 1) ^ 2 ≤ ‖w + x‖ ^ 2 := by
          rw [hpyth, hx_norm]
          nlinarith [sq_nonneg ‖w‖]
        have h2 : ‖w + x‖ ^ 2 ≤ r_cov ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw_ball 2
        nlinarith
      have hw_norm : ‖w‖ ≤ 2 * r_cov + 1 := by
        have htri := norm_sub_le (w + x) x
        have heq : (w + x) - x = w := add_sub_cancel_right w x
        rw [heq, hx_norm] at htri
        linarith
      refine ⟨Fin.snoc v w, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases (by simpa [Fin.snoc_last] using hwM) (fun j => ?_) i
        simpa [Fin.snoc_castSucc] using hvM j
      · rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc, Fin.snoc_last] at hc
        have hc_sum : (∑ j : Fin m, c j.castSucc • v j) + c (Fin.last m) • w = 0 := by
          simpa [Fin.snoc_castSucc] using hc
        have hclast : c (Fin.last m) = 0 := by
          by_contra hcne
          have hw_eq : w = -(c (Fin.last m))⁻¹ • ∑ j : Fin m, c j.castSucc • v j := by
            have h1 : c (Fin.last m) • w = -∑ j : Fin m, c j.castSucc • v j :=
              eq_neg_of_add_eq_zero_right hc_sum
            calc
              w = (c (Fin.last m))⁻¹ • (c (Fin.last m) • w) := by
                rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
              _ = (c (Fin.last m))⁻¹ • (-∑ j : Fin m, c j.castSucc • v j) := by rw [h1]
              _ = -(c (Fin.last m))⁻¹ • ∑ j : Fin m, c j.castSucc • v j := by
                rw [smul_neg, neg_smul]
          have hwS : w ∈ S := by
            rw [hw_eq]
            refine Submodule.smul_mem S _ (Submodule.sum_mem S (fun j _ => ?_))
            exact Submodule.smul_mem S _ (Submodule.subset_span ⟨j, rfl⟩)
          exact hw_not_S hwS
        rw [hclast, zero_smul, add_zero] at hc_sum
        have hc_front := (Fintype.linearIndependent_iff.mp hv_li) (fun j => c j.castSucc) hc_sum
        intro i
        exact Fin.lastCases hclast (fun j => hc_front j) i
      · intro i
        refine Fin.lastCases (by simpa [Fin.snoc_last] using hw_norm) (fun j => ?_) i
        simpa [Fin.snoc_castSucc] using hv_bd j
  rcases hind_build d le_rfl with ⟨v, hvM, hv_li, hv_bd⟩
  have hd_ge_one : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hconst : 2 * r_cov + 1 ≤ 33 * Δ * Real.sqrt (d : ℝ) := by
    dsimp [r_cov]
    nlinarith
  exact ⟨v, hvM, hv_li, fun j => le_trans (hv_bd j) hconst⟩

end StableLatticeDeterminants

end HadamardCount.Multiscale
