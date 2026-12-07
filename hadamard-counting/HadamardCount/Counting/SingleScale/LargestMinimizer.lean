/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Submission.Filtration
public import HadamardCount.LatticePoints.DualInSpan
import HadamardCount.LatticePoints.Sublattices

/-!
# The potential and its largest minimizer

The determinant potential of Section 3, for integer rows in `ℤⁿ`. `anchorLattice anchors` is the
saturated lattice `Λ(W_S) = W_S ∩ ℤⁿ` of the orthogonal complement `W_S` of the
anchors, and `potential R L'` is `P_R(L') = log det L' - rank(L') log R`. The
potential is submodular on saturated sublattices (`potential_submodular`, the
inequality (3.1)). For `R > 1` and `L ≤ ℤⁿ`, the potential has a largest minimizer
`U_R(L)` among the saturated sublattices of `L`. These minimizers nest along saturated
inclusions (`largestMinimizer_le_of_primitive`). The scaled projection `R⁻¹ Q` of `L`
orthogonal to the minimizer is weakly stable. So is the dual of `U_R(L)` in its span,
scaled by `R`. For `L = Λ(W_S)`, the minimizer is `Λ(U)` for the subspace `U` of
Section 3. Dual coarea gives the rank and covolume of the lattice for a new row
(`dual_drop_det`).
-/

public section

namespace HadamardCount.SingleScale

open Module Real Matrix
open ReverseMinkowski
open Submission.QuotientLattice
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace HadamardCount.LatticePoints

section LargestMinimizer

/-- An integer row `Fin n → ℤ` as a vector of `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def rowVec {n : ℕ} (r : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j => (r j : ℝ))

@[simp]
theorem rowVec_apply {n : ℕ} (r : Fin n → ℤ) (j : Fin n) :
    rowVec r j = (r j : ℝ) := rfl

theorem rowVec_injective {n : ℕ} : Function.Injective (rowVec (n := n)) := by
  intro r₁ r₂ h
  ext j
  have hj : rowVec r₁ j = rowVec r₂ j := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x j) h
  exact Int.cast_injective hj

theorem rowVec_inner {n : ℕ} (r₁ r₂ : Fin n → ℤ) :
    ⟪rowVec r₁, rowVec r₂⟫_ℝ = ∑ j : Fin n, (r₁ j : ℝ) * (r₂ j : ℝ) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [rowVec, mul_comm]

theorem rowVec_norm_sq_of_sign {n : ℕ} (r : Fin n → ℤ) (hr : ∀ j, r j = 1 ∨ r j = -1) :
    ‖rowVec r‖ ^ 2 = (n : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, rowVec_inner]
  have hterm : ∀ j : Fin n, (r j : ℝ) * (r j : ℝ) = 1 := by
    intro j
    rcases hr j with h | h <;> simp [h]
  simp [hterm]

/-- The integer lattice `ℤⁿ` inside `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def ZVec (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (fun i : Fin n => (EuclideanSpace.basisFun (Fin n) ℝ i :
    EuclideanSpace ℝ (Fin n))))

theorem rowVec_mem_ZVec {n : ℕ} (r : Fin n → ℤ) : rowVec r ∈ ZVec n := by
  refine (Submodule.mem_span_range_iff_exists_fun (R := ℤ)).2 ⟨r, ?_⟩
  ext j
  simp [rowVec_apply, EuclideanSpace.basisFun_apply, Pi.single_apply]

theorem mem_ZVec_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ZVec n ↔ ∃ r : Fin n → ℤ, rowVec r = x := by
  constructor
  · intro hx
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ℤ)).1 hx with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [← hr]
    ext j
    simp [rowVec_apply, EuclideanSpace.basisFun_apply, Pi.single_apply]
  · rintro ⟨r, rfl⟩
    exact rowVec_mem_ZVec r

scoped instance instDiscreteTopologyZVec (n : ℕ) : DiscreteTopology (ZVec n) := by
  unfold ZVec
  exact Commons.Lattice.Discrete.discreteTopology_span_linIndep
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent

theorem ZVec_isZLattice (n : ℕ) : IsZLattice ℝ (ZVec n) := by
  refine IsZLattice.mk (span_top := ?_)
  unfold ZVec
  rw [Submodule.span_span_of_tower]
  exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq

theorem finrank_ZVec (n : ℕ) : Module.finrank ℤ (ZVec n) = n := by
  have : IsZLattice ℝ (ZVec n) := ZVec_isZLattice n
  rw [ZLattice.rank ℝ (ZVec n)]
  simp

/-- Every discrete sublattice of `ℤⁿ` has covolume at least one. -/
theorem one_le_det_of_le_ZVec {n : ℕ}
    (L' : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hL' : L' ≤ ZVec n)
    [DiscreteTopology L'] :
    1 ≤ ReverseMinkowski.determinant L' := by
  classical
  by_cases hr0 : Module.finrank ℤ L' = 0
  · have hbot : L' = ⊥ := Submission.Filtration.eq_bot_of_finrank_zero hr0
    have hdet1 : ReverseMinkowski.determinant L' = 1 :=
      (Submission.Uncrossing.det_eq_of_eq hbot).trans Submission.Filtration.det_bot
    rw [hdet1]
  · let r := Module.finrank ℤ L'
    have : Module.Free ℤ L' := instModuleFree_of_discrete_submodule L'
    have : Module.Finite ℤ L' := instModuleFinite_of_discrete_submodule L'
    let b := Module.finBasis ℤ L'
    have hz : ∀ i : Fin r, ∃ z : Fin n → ℤ,
      rowVec z = ((b i : L') : EuclideanSpace ℝ (Fin n)) :=
      fun i => (mem_ZVec_iff _).1 (hL' (b i).2)
    let z : Fin r → Fin n → ℤ := fun i => Classical.choose (hz i)
    have hz_spec : ∀ i : Fin r, rowVec (z i) = ((b i : L') : EuclideanSpace ℝ (Fin n)) :=
      fun i => Classical.choose_spec (hz i)
    let Gℤ : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i j => ∑ k : Fin n, z i k * z j k)
    have hgram : Matrix.gram ℝ (fun i : Fin r => ((b i : L') : EuclideanSpace ℝ (Fin n))) =
        Gℤ.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp only [Matrix.gram, Matrix.map_apply, Gℤ, Matrix.of_apply]
      rw [← hz_spec i, ← hz_spec j, rowVec_inner]
      push_cast
      rfl
    have hdet_cast : (Matrix.gram ℝ (fun i : Fin r =>
      ((b i : L') : EuclideanSpace ℝ (Fin n)))).det =
        ((Gℤ.det : ℤ) : ℝ) := by
      rw [hgram]
      exact ((Int.castRingHom ℝ).map_det Gℤ).symm
    have hpos : 0 < (Matrix.gram ℝ (fun i : Fin r =>
      ((b i : L') : EuclideanSpace ℝ (Fin n)))).det :=
      Submission.Uncrossing.det_gram_finBasis_pos (L := L')
    rw [hdet_cast] at hpos
    have hZ_pos : (0 : ℤ) < Gℤ.det := Int.cast_pos.mp hpos
    have hZ_one : (1 : ℤ) ≤ Gℤ.det := by omega
    have hR_one : (1 : ℝ) ≤ ((Gℤ.det : ℤ) : ℝ) := by exact_mod_cast hZ_one
    have hdet_eq : ReverseMinkowski.determinant L' = Real.sqrt ((Gℤ.det : ℤ) : ℝ) := by
      rw [← hdet_cast]
      exact Submission.Uncrossing.det_eq_sqrt_gram_any_basis (L := L') b
    rw [hdet_eq]
    calc
      (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt ((Gℤ.det : ℤ) : ℝ) := Real.sqrt_le_sqrt hR_one

/-- The real subspace spanned by a list of anchor rows. -/
@[expose]
noncomputable def anchorSubspace {n : ℕ} (anchors : List (Fin n → ℤ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range (fun i : Fin anchors.length => rowVec (anchors[i])))

/-- The orthogonal complement `W_S` of the span of the anchor rows. -/
@[expose]
noncomputable def anchorOrth {n : ℕ} (anchors : List (Fin n → ℤ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (anchorSubspace anchors)ᗮ

/-- The saturated lattice `Λ(W_S) = W_S ∩ ℤⁿ`. -/
@[expose]
noncomputable def anchorLattice {n : ℕ} (anchors : List (Fin n → ℤ)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (anchorOrth anchors).restrictScalars ℤ ⊓ ZVec n

theorem L_W_le_ZVec {n : ℕ} (anchors : List (Fin n → ℤ)) :
    anchorLattice anchors ≤ ZVec n := inf_le_right

/-- The vectors of `L` orthogonal to the row `x`. -/
@[expose]
noncomputable def stepLattice {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (x : Fin n → ℤ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  L ⊓ (Submodule.span ℝ {rowVec x})ᗮ.restrictScalars ℤ

theorem L_step_le {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (x : Fin n → ℤ) :
    stepLattice L x ≤ L := inf_le_left

theorem primitive_L_step {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (x :
    Fin n → ℤ) :
    Primitive (stepLattice L x) L :=
  HadamardCount.LatticePoints.primitive_inter_real_subspace L (Submodule.span ℝ {rowVec x})ᗮ

theorem L_step_eq_self_of_mem {n : ℕ} (anchors : List (Fin n → ℤ)) (x : Fin n → ℤ)
    (hx : rowVec x ∈ anchorSubspace anchors) :
    stepLattice (anchorLattice anchors) x = anchorLattice anchors := by
  ext v
  simp only [stepLattice, anchorLattice, anchorOrth, Submodule.mem_inf]
  constructor
  · intro hv
    exact hv.1
  · rintro ⟨hvW, hvZ⟩
    refine ⟨⟨hvW, hvZ⟩, ?_⟩
    change v ∈ (Submodule.span ℝ {rowVec x})ᗮ
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨a, rfl⟩
    rw [real_inner_smul_left, (Submodule.mem_orthogonal (anchorSubspace anchors) v).1 hvW _ hx,
      mul_zero]

/-- A discrete lattice in `ℝⁿ` has rank at most `n`. -/
theorem lattice_rank_le {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] : Module.finrank ℤ L ≤ n := by
  rw [← Commons.Lattice.Discrete.finrank_span_eq_finrank n L]
  simpa using (Submodule.finrank_le (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n)))))

/-- The two projections, with the part in `U` scaled by a nonzero `R`, determine the row. -/
theorem eq_of_scaled_projections {n : ℕ} (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {R : ℝ} (hR : R ≠ 0) {v w : EuclideanSpace ℝ (Fin n)}
    (hQ : Uᗮ.starProjection v = Uᗮ.starProjection w)
    (hU : R • U.starProjection v = R • U.starProjection w) : v = w := by
  have hp : U.starProjection v = U.starProjection w := by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin n) => R⁻¹ • x) hU
    simpa only [smul_smul, inv_mul_cancel₀ hR, one_smul] using h
  calc
    v = U.starProjection v + Uᗮ.starProjection v := proj_decomp U v
    _ = U.starProjection w + Uᗮ.starProjection w := by rw [hp, hQ]
    _ = w := (proj_decomp U w).symm

/-- The potential `P_R(L') = log det L' - rank(L') log R`. -/
@[expose]
noncomputable def potential {n : ℕ} (R : ℝ)
    (L' : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L'] : ℝ :=
  Real.log (ReverseMinkowski.determinant L') - (Module.finrank ℤ L' : ℝ) * Real.log R

theorem potential_bot {n : ℕ} (R : ℝ) :
    @potential n R ⊥
      (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
        ⊥) bot_le) = 0 := by
  have : DiscreteTopology (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := ⊥) bot_le
  unfold potential
  have hdet : ReverseMinkowski.determinant (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) = 1 :=
    Submission.Filtration.det_bot
  have : Module.Free ℤ (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :=
    instModuleFree_of_discrete_submodule _
  have : Module.Finite ℤ (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :=
    instModuleFinite_of_discrete_submodule _
  have hfin : Module.finrank ℤ (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) = 0 :=
    Module.finrank_eq_zero_of_subsingleton ℤ _
  rw [hdet, hfin]
  simp

theorem finrank_le_of_le_ZVec {n : ℕ}
    (L' : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hL' : L' ≤ ZVec n) :
    Module.finrank ℤ L' ≤ n := by
  have : DiscreteTopology L' :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L') hL'
  have : Module.Free ℤ L' := instModuleFree_of_discrete_submodule L'
  have : Module.Finite ℤ L' := instModuleFinite_of_discrete_submodule L'
  have : Module.Free ℤ (ZVec n) := instModuleFree_of_discrete_submodule (ZVec n)
  have : Module.Finite ℤ (ZVec n) := instModuleFinite_of_discrete_submodule (ZVec n)
  have hle := Submission.QuotientLattice.finrank_le_of_le hL'
  rwa [finrank_ZVec] at hle

theorem potential_ge_neg_n_log {n : ℕ} {R : ℝ} (hR : 1 < R)
    (L' : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hL' : L' ≤ ZVec n)
    [DiscreteTopology L'] :
    -(n : ℝ) * Real.log R ≤ potential R L' := by
  have hdet1 : 1 ≤ ReverseMinkowski.determinant L' := one_le_det_of_le_ZVec L' hL'
  have hlog_det : 0 ≤ Real.log (ReverseMinkowski.determinant L') :=
    Real.log_nonneg hdet1
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR.le
  have hrk : (Module.finrank ℤ L' : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast finrank_le_of_le_ZVec L' hL'
  unfold potential
  nlinarith

theorem primitive_trans {n : ℕ} {A B C : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hAB : Primitive A B) (hBC : Primitive B C) : Primitive A C := by
  intro x
  constructor
  · intro hx
    exact ⟨Primitive.le hBC (Primitive.le hAB hx), mem_realSpan hx⟩
  · rintro ⟨hxC, hxSpan⟩
    have hxB_span : x ∈ realSpan B :=
      Submission.Uncrossing.realSpan_mono (Primitive.le hAB) hxSpan
    have hxB : x ∈ B := (hBC x).mpr ⟨hxC, hxB_span⟩
    exact (hAB x).mpr ⟨hxB, hxSpan⟩

/-- Uncrossing preserves the total rank and bounds the product of covolumes. -/
theorem uncrossing_log_det_rank {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    {M₁ M₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology M₁]
      [DiscreteTopology M₂]
    (h₁ : M₁ ≤ L) (h₂ : M₂ ≤ L) (hp₁ : Primitive M₁ L) (hp₂ : Primitive M₂ L) :
    let I := M₁ ⊓ M₂
    let S := Submission.Filtration.primitiveClosure L (M₁ ⊔ M₂)
    have : DiscreteTopology I :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := M₁) (ℒ' := I) inf_le_left
    have : DiscreteTopology S :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := S) inf_le_left
    Real.log (determinant S) + Real.log (determinant I) ≤
        Real.log (determinant M₁) + Real.log (determinant M₂) ∧
      (Module.finrank ℤ S : ℝ) + (Module.finrank ℤ I : ℝ) =
        (Module.finrank ℤ M₁ : ℝ) + (Module.finrank ℤ M₂ : ℝ) := by
  classical
  let I := M₁ ⊓ M₂
  let S := Submission.Filtration.primitiveClosure L (M₁ ⊔ M₂)
  have : DiscreteTopology I :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := M₁) (ℒ' := I) inf_le_left
  have : DiscreteTopology S :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := S) inf_le_left
  have : DiscreteTopology ↥(M₁ ⊔ M₂) :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' :=
      M₁ ⊔ M₂) (sup_le h₁ h₂)
  have hrank_uncross := Commons.Lattice.Finrank.finrank_sup_add_finrank_inf_eq_of_discrete h₁ h₂
  have hrank_clo := Submission.Filtration.finrank_closure_eq (sup_le h₁ h₂)
  have hdet_uncross := Submission.Uncrossing.uncrossing_det h₁ h₂ hp₁ hp₂
  have hdet_clo := Submission.Filtration.det_closure_le_det (sup_le h₁ h₂)
  have hdetS_pos : 0 < ReverseMinkowski.determinant S := Submission.Uncrossing.det_pos (L := S)
  have hdetI_pos : 0 < ReverseMinkowski.determinant I := Submission.Uncrossing.det_pos (L := I)
  have hdet1_pos : 0 < ReverseMinkowski.determinant M₁ :=
    Submission.Uncrossing.det_pos (L := M₁)
  have hdet2_pos : 0 < ReverseMinkowski.determinant M₂ :=
    Submission.Uncrossing.det_pos (L := M₂)
  have hdet_mul_le : ReverseMinkowski.determinant S * ReverseMinkowski.determinant I ≤
      ReverseMinkowski.determinant M₁ * ReverseMinkowski.determinant M₂ :=
    le_trans (mul_le_mul_of_nonneg_right hdet_clo hdetI_pos.le) hdet_uncross
  have hlog_le : Real.log (ReverseMinkowski.determinant S) + Real.log
    (ReverseMinkowski.determinant I) ≤
      Real.log (ReverseMinkowski.determinant M₁) + Real.log (ReverseMinkowski.determinant M₂) :=
        by
    rw [← Real.log_mul hdetS_pos.ne' hdetI_pos.ne', ← Real.log_mul hdet1_pos.ne' hdet2_pos.ne']
    exact Real.log_le_log (mul_pos hdetS_pos hdetI_pos) hdet_mul_le
  have hrank_eq : (Module.finrank ℤ S : ℝ) + (Module.finrank ℤ I : ℝ) =
      (Module.finrank ℤ M₁ : ℝ) + (Module.finrank ℤ M₂ : ℝ) := by
    have hnat : Module.finrank ℤ S + Module.finrank ℤ I =
        Module.finrank ℤ M₁ + Module.finrank ℤ M₂ := by
      rw [hrank_clo]
      exact hrank_uncross
    exact_mod_cast hnat
  exact ⟨hlog_le, hrank_eq⟩

theorem potential_submodular {n : ℕ} (R : ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    {M₁ M₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology M₁]
      [DiscreteTopology M₂]
    (h₁ : M₁ ≤ L) (h₂ : M₂ ≤ L) (hp₁ : Primitive M₁ L) (hp₂ : Primitive M₂ L) :
    let I := M₁ ⊓ M₂
    let S := Submission.Filtration.primitiveClosure L (M₁ ⊔ M₂)
    have : DiscreteTopology I :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := M₁) (ℒ' := I) inf_le_left
    have : DiscreteTopology S :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := S) inf_le_left
    Primitive I L ∧ Primitive S L ∧ potential R S + potential R I ≤
      potential R M₁ + potential R M₂ := by
  classical
  let I := M₁ ⊓ M₂
  let S := Submission.Filtration.primitiveClosure L (M₁ ⊔ M₂)
  have : DiscreteTopology I :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := M₁) (ℒ' := I) inf_le_left
  have : DiscreteTopology S :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := S) inf_le_left
  have hpI_L : Primitive I L :=
    primitive_trans (Submission.Uncrossing.inter_primitive_left hp₂ h₁) hp₁
  have hpS_L : Primitive S L := Submission.Filtration.closure_primitive (sup_le h₁ h₂)
  obtain ⟨hlog_le, hrank_eq⟩ := uncrossing_log_det_rank L h₁ h₂ hp₁ hp₂
  refine ⟨hpI_L, hpS_L, ?_⟩
  unfold potential
  linarith [congrArg (fun x => x * Real.log R) hrank_eq]

private lemma cand_finite {n : ℕ} (R : ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hL : L ≤ ZVec n) :
    have : DiscreteTopology L :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L) hL
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin n)) | ∃ (hM : M ≤ L),
      have : DiscreteTopology M :=
        Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hM
      Primitive M L ∧ ReverseMinkowski.determinant M ≤ R ^ n}.Finite := by
  have : DiscreteTopology L :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L) hL
  let Sset := {M : Submodule ℤ (EuclideanSpace ℝ (Fin n)) | ∃ (hM : M ≤ L),
    have : DiscreteTopology M :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hM
    Primitive M L ∧ ReverseMinkowski.determinant M ≤ R ^ n}
  let Uset := ⋃ r ∈ Finset.range (n + 1),
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin n)) | ∃ (hM : M ≤ L),
      have : DiscreteTopology M :=
        Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hM
      Module.finrank ℤ M = r ∧ ReverseMinkowski.determinant M ≤ R ^ n}
  have hU_fin : Uset.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet (Finset.range (n + 1))) (fun r _ => ?_)
    exact HadamardCount.LatticePoints.finite_sublattices_of_det_le L (R ^ n)
  refine hU_fin.subset ?_
  rintro M ⟨hM, _, hdet⟩
  have hM_Z : M ≤ ZVec n := le_trans hM hL
  have hrk : Module.finrank ℤ M < n + 1 := Nat.lt_succ_of_le (finrank_le_of_le_ZVec M hM_Z)
  exact Set.mem_biUnion (Finset.mem_range.mpr hrk) ⟨hM, rfl, hdet⟩

/-- For `R > 1` and `L ≤ ℤⁿ`, the potential has a minimizer `U` among the saturated
sublattices of `L` whose rank is largest among all minimizers. -/
theorem exists_largestMinimizer {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) :
    ∃ (U : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hU : U ≤ L),
      Primitive U L ∧
      (∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hM : M ≤ L),
        Primitive M L →
          @potential n R U
            (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
              U) (le_trans hU hL)) ≤
          @potential n R M
            (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
              M) (le_trans hM hL))) ∧
      (∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hM : M ≤ L),
        Primitive M L →
          @potential n R M
            (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
              M) (le_trans hM hL)) ≤
          @potential n R U
            (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
              U) (le_trans hU hL)) →
          Module.finrank ℤ M ≤ Module.finrank ℤ U) := by
  classical
  have : DiscreteTopology L :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L) hL
  let cand := {M : Submodule ℤ (EuclideanSpace ℝ (Fin n)) | ∃ (hM : M ≤ L),
    have : DiscreteTopology M :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := M) hM
    Primitive M L ∧ ReverseMinkowski.determinant M ≤ R ^ n}
  have hfin : cand.Finite := cand_finite R L hL
  let potVal : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ := fun M =>
    if hM : M ≤ L then
      @potential n R M
        (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
          M) (le_trans hM hL))
    else 0
  have hbot_mem : (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) ∈ cand := by
    refine ⟨bot_le, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        exact ⟨(bot_le : (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) ≤ L) hx,
          mem_realSpan hx⟩
      · rintro ⟨_, hxSpan⟩
        simpa [realSpan] using hxSpan
    · have hdet_bot : @ReverseMinkowski.determinant n ⊥
          (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' :=
            ⊥) bot_le) = 1 :=
        (Submission.Uncrossing.det_eq_of_eq rfl).trans Submission.Filtration.det_bot
      rw [hdet_bot]
      exact one_le_pow₀ hR.le
  have hne : hfin.toFinset.Nonempty := ⟨⊥, (Set.Finite.mem_toFinset hfin).2 hbot_mem⟩
  let minPot := hfin.toFinset.inf' hne potVal
  let minSet := hfin.toFinset.filter (fun M => potVal M = minPot)
  have hmin_ne : minSet.Nonempty := by
    rcases Finset.exists_min_image hfin.toFinset potVal hne with ⟨M, hM, hMmin⟩
    refine ⟨M, Finset.mem_filter.2 ⟨hM, le_antisymm ?_ (Finset.inf'_le potVal hM)⟩⟩
    exact Finset.le_inf' hne potVal (fun N hN => hMmin N hN)
  rcases Finset.exists_max_image minSet (fun M => Module.finrank ℤ M) hmin_ne with
    ⟨U, hU_mem, hU_max⟩
  have hU_fin : U ∈ hfin.toFinset := (Finset.mem_filter.1 hU_mem).1
  have hU_pot_eq : potVal U = minPot := (Finset.mem_filter.1 hU_mem).2
  rcases (Set.Finite.mem_toFinset hfin).1 hU_fin with ⟨hU_le, hU_prim, _⟩
  have hpotU_val : potVal U = @potential n R U
      (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
        U) (le_trans hU_le hL)) := by
    dsimp [potVal]
    simp [hU_le]
  have hpotU_le_zero : @potential n R U
      (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
        U) (le_trans hU_le hL)) ≤ 0 := by
    have hbot_pot : @potential n R U
        (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
          U) (le_trans hU_le hL)) ≤ potVal ⊥ := by
      rw [← hpotU_val, hU_pot_eq]
      exact Finset.inf'_le potVal ((Set.Finite.mem_toFinset hfin).2 hbot_mem)
    have hbot_val : potVal ⊥ = 0 := by
      dsimp [potVal]
      simp only [bot_le, ↓reduceDIte]
      have hEq := @potential_bot n R
      convert hEq using 2
    linarith
  have hmin_all : ∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hM : M ≤ L),
      Primitive M L →
        @potential n R U
          (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
            U) (le_trans hU_le hL)) ≤
        @potential n R M
          (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
            M) (le_trans hM hL)) := by
    intro M hM hpM
    have hDT_M : DiscreteTopology M :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
        M) (le_trans hM hL)
    let _ := hDT_M
    by_cases hdet : ReverseMinkowski.determinant M ≤ R ^ n
    · have hMcand : M ∈ hfin.toFinset := by
        refine (Set.Finite.mem_toFinset hfin).2 ⟨hM, hpM, ?_⟩
        convert hdet using 2
      have hle : minPot ≤ potVal M := Finset.inf'_le potVal hMcand
      rw [← hU_pot_eq, hpotU_val] at hle
      have hMval : potVal M = @potential n R M hDT_M := by
        dsimp [potVal]
        simp [hM]
      rwa [hMval] at hle
    · have hgt : R ^ n < ReverseMinkowski.determinant M := lt_of_not_ge hdet
      have hRn_pos : 0 < R ^ n := pow_pos (lt_trans zero_lt_one hR) n
      have hlog_gt : (n : ℝ) * Real.log R < Real.log (ReverseMinkowski.determinant M) := by
        rw [← Real.log_pow]
        exact Real.log_lt_log hRn_pos hgt
      have hrk_le : (Module.finrank ℤ M : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast finrank_le_of_le_ZVec M (le_trans hM hL)
      have hlogR_pos : 0 < Real.log R := Real.log_pos hR
      have hM_pos : 0 < @potential n R M hDT_M := by
        unfold potential
        nlinarith
      linarith
  refine ⟨U, hU_le, hU_prim, hmin_all, ?_⟩
  intro M hM hpM hleU
  have hDT_M : DiscreteTopology M :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
      M) (le_trans hM hL)
  let _ := hDT_M
  have hM_le_zero : @potential n R M hDT_M ≤ 0 := le_trans hleU hpotU_le_zero
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR
  have hrk_le : (Module.finrank ℤ M : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast finrank_le_of_le_ZVec M (le_trans hM hL)
  have hdetM_le : ReverseMinkowski.determinant M ≤ R ^ n := by
    have hlogM : Real.log (ReverseMinkowski.determinant M) ≤ (n : ℝ) * Real.log R := by
      unfold potential at hM_le_zero
      nlinarith
    rw [← Real.log_pow] at hlogM
    exact (Real.log_le_log_iff (Submission.Uncrossing.det_pos (L := M))
      (pow_pos (lt_trans zero_lt_one hR) n)).1 hlogM
  have hMcand : M ∈ hfin.toFinset := by
    refine (Set.Finite.mem_toFinset hfin).2 ⟨hM, hpM, ?_⟩
    convert hdetM_le using 2
  have hU_le_M := hmin_all M hM hpM
  have hM_eq : potVal M = minPot := by
    have hMval : potVal M = @potential n R M hDT_M := by
      dsimp [potVal]
      simp [hM]
    rw [hMval, ← hU_pot_eq, hpotU_val]
    exact le_antisymm hleU hU_le_M
  exact hU_max M (Finset.mem_filter.2 ⟨hMcand, hM_eq⟩)

open Classical in
/-- The largest minimizer `U_R(L)`: a minimizer of the potential of largest rank among
the saturated sublattices of `L`, for `L ≤ ℤⁿ` and `R > 1`; the zero lattice
otherwise. -/
@[expose]
noncomputable def largestMinimizer {n : ℕ} (R : ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  if h : L ≤ ZVec n ∧ 1 < R then
    Classical.choose (exists_largestMinimizer h.2 h.1)
  else ⊥

theorem largestMinimizer_le {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) :
    largestMinimizer R L ≤ L := by
  unfold largestMinimizer
  rw [dite_eq_left ⟨hL, hR⟩]
  exact Classical.choose (Classical.choose_spec (exists_largestMinimizer hR hL))

theorem largestMinimizer_discrete {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) :
    DiscreteTopology (largestMinimizer R L) :=
  Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n)
    (ℒ' := largestMinimizer R L) (le_trans (largestMinimizer_le hR hL) hL)

theorem largestMinimizer_primitive {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) :
    Primitive (largestMinimizer R L) L := by
  unfold largestMinimizer
  rw [dite_eq_left ⟨hL, hR⟩]
  exact (Classical.choose_spec (Classical.choose_spec (exists_largestMinimizer hR hL))).1

theorem potential_eq_of_eq {n : ℕ} {R : ℝ}
    {A B : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    [hA : DiscreteTopology A] [hB : DiscreteTopology B] (h : A = B) :
    potential R A = potential R B := by
  subst h
  cases Subsingleton.elim hA hB
  rfl

theorem largestMinimizer_min {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n)
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hM : M ≤ L) (hpM : Primitive M L)
    [DiscreteTopology (largestMinimizer R L)] [DiscreteTopology M] :
    potential R (largestMinimizer R L) ≤ potential R M := by
  let U₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
    Classical.choose (exists_largestMinimizer hR hL)
  have hspec := Classical.choose_spec (Classical.choose_spec (exists_largestMinimizer hR hL))
  have h := hspec.2.1 M hM hpM
  have hU_eq : largestMinimizer R L = U₀ := by
    unfold largestMinimizer
    exact dite_eq_left ⟨hL, hR⟩
  have hU_le : U₀ ≤ L :=
    Classical.choose (Classical.choose_spec (exists_largestMinimizer hR hL))
  have : DiscreteTopology U₀ :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n)
      (ℒ' := U₀) (le_trans hU_le hL)
  have hpot_U := potential_eq_of_eq (R := R) hU_eq
  have hpot_M : @potential n R M inferInstance =
      @potential n R M
        (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
          M) (le_trans hM hL)) :=
    potential_eq_of_eq (R := R) rfl
  linarith

theorem largestMinimizer_max_finrank {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n)
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hM : M ≤ L) (hpM : Primitive M L)
    [DiscreteTopology (largestMinimizer R L)] [DiscreteTopology M]
    (hle : potential R M ≤ potential R (largestMinimizer R L)) :
    Module.finrank ℤ M ≤ Module.finrank ℤ (largestMinimizer R L) := by
  let U₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
    Classical.choose (exists_largestMinimizer hR hL)
  have hspec := Classical.choose_spec (Classical.choose_spec (exists_largestMinimizer hR hL))
  have h := hspec.2.2 M hM hpM
  have hU_le : U₀ ≤ L :=
    Classical.choose (Classical.choose_spec (exists_largestMinimizer hR hL))
  have hU_eq : U₀ = largestMinimizer R L := by
    symm
    unfold largestMinimizer
    rw [dite_eq_left ⟨hL, hR⟩]
  have : DiscreteTopology U₀ :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n)
      (ℒ' := U₀) (le_trans hU_le hL)
  have hpot_U := potential_eq_of_eq (R := R) hU_eq
  have hpot_M : @potential n R M inferInstance =
      @potential n R M
        (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
          M) (le_trans hM hL)) :=
    potential_eq_of_eq (R := R) rfl
  have hle' : @potential n R M
      (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
        M) (le_trans hM hL)) ≤
      @potential n R U₀
        (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n)
          (ℒ' := U₀) (le_trans hU_le hL)) := by
    linarith
  rw [← hU_eq]
  exact h hle'

theorem largestMinimizer_le_of_eq_min {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n)
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hM : M ≤ L) (hpM : Primitive M L)
    [DiscreteTopology (largestMinimizer R L)] [DiscreteTopology M]
    (hle : potential R M ≤ potential R (largestMinimizer R L)) :
    M ≤ largestMinimizer R L := by
  classical
  let U := largestMinimizer R L
  have hU_le : U ≤ L := largestMinimizer_le hR hL
  have hU_prim : Primitive U L := largestMinimizer_primitive hR hL
  have : DiscreteTopology L :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L) hL
  have : DiscreteTopology U := largestMinimizer_discrete hR hL
  have : DiscreteTopology M :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
      M) (le_trans hM hL)
  let I := M ⊓ U
  let S := Submission.Filtration.primitiveClosure L (M ⊔ U)
  have hI_le : I ≤ L := le_trans inf_le_left hM
  have hS_le : S ≤ L := inf_le_left
  have : DiscreteTopology I :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := I) hI_le
  have : DiscreteTopology S :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
      S) (le_trans hS_le hL)
  rcases potential_submodular R L hM hU_le hpM hU_prim with ⟨hpI, hpS, hsub⟩
  have hU_le_I : potential R U ≤ potential R I := largestMinimizer_min hR hL hI_le hpI
  have hU_le_S : potential R U ≤ potential R S := largestMinimizer_min hR hL hS_le hpS
  have hS_le_U : potential R S ≤ potential R U := by linarith
  have hfin_S_le : Module.finrank ℤ S ≤ Module.finrank ℤ U :=
    largestMinimizer_max_finrank hR hL hS_le hpS hS_le_U
  have hU_le_S_sub : U ≤ S := by
    intro x hx
    exact ⟨hU_le hx, mem_realSpan (le_sup_right (a := M) (b := U) hx)⟩
  have : Module.Free ℤ U := instModuleFree_of_discrete_submodule U
  have : Module.Finite ℤ U := instModuleFinite_of_discrete_submodule U
  have : Module.Free ℤ S := instModuleFree_of_discrete_submodule S
  have : Module.Finite ℤ S := instModuleFinite_of_discrete_submodule S
  have hfin_U_le : Module.finrank ℤ U ≤ Module.finrank ℤ S :=
    Submission.QuotientLattice.finrank_le_of_le hU_le_S_sub
  have hfin_eq : Module.finrank ℤ U = Module.finrank ℤ S := le_antisymm hfin_U_le hfin_S_le
  have hspan_eq : realSpan U = realSpan S := by
    apply Submodule.eq_of_le_of_finrank_eq (Submission.Uncrossing.realSpan_mono hU_le_S_sub)
    have h1 := Commons.Lattice.Discrete.finrank_span_eq_finrank n U
    have h2 := Commons.Lattice.Discrete.finrank_span_eq_finrank n S
    change Module.finrank ℝ (Submodule.span ℝ (U : Set (EuclideanSpace ℝ (Fin n)))) =
      Module.finrank ℝ (Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin n))))
    rw [h1, h2, hfin_eq]
  intro x hxM
  have hxS : x ∈ S := ⟨hM hxM, mem_realSpan (le_sup_left (a := M) (b := U) hxM)⟩
  have hxSpanU : x ∈ realSpan U := by
    rw [hspan_eq]
    exact mem_realSpan hxS
  exact (hU_prim x).mpr ⟨hM hxM, hxSpanU⟩

/-- For `R > 1` and a saturated inclusion `L₁ ≤ L₂ ≤ ℤⁿ`, the minimizers satisfy
`U_R(L₁) ≤ U_R(L₂)`. The minimum potential on `L₁` is at least the minimum on `L₂`. -/
theorem largestMinimizer_le_of_primitive {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hL₂ : L₂ ≤ ZVec n) (h₁₂ : L₁ ≤ L₂) (hp₁₂ : Primitive L₁ L₂)
    [DiscreteTopology (largestMinimizer R L₁)] [DiscreteTopology (largestMinimizer R L₂)] :
    largestMinimizer R L₁ ≤ largestMinimizer R L₂ ∧ potential R (largestMinimizer R L₂) ≤
      potential R (largestMinimizer R L₁) := by
  classical
  have hL₁ : L₁ ≤ ZVec n := le_trans h₁₂ hL₂
  let U₁ := largestMinimizer R L₁
  let U₂ := largestMinimizer R L₂
  have : DiscreteTopology L₁ :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L₁) hL₁
  have : DiscreteTopology L₂ :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L₂) hL₂
  have hU₁_L₁ : U₁ ≤ L₁ := largestMinimizer_le hR hL₁
  have hU₁_L₂ : U₁ ≤ L₂ := le_trans hU₁_L₁ h₁₂
  have hU₂_L₂ : U₂ ≤ L₂ := largestMinimizer_le hR hL₂
  have hpU₁_L₁ : Primitive U₁ L₁ := largestMinimizer_primitive hR hL₁
  have hpU₁_L₂ : Primitive U₁ L₂ := primitive_trans hpU₁_L₁ hp₁₂
  have hpU₂_L₂ : Primitive U₂ L₂ := largestMinimizer_primitive hR hL₂
  have hpot_le : potential R U₂ ≤ potential R U₁ :=
    largestMinimizer_min hR hL₂ hU₁_L₂ hpU₁_L₂
  let I := U₁ ⊓ U₂
  let S := Submission.Filtration.primitiveClosure L₂ (U₁ ⊔ U₂)
  have hI_L₁ : I ≤ L₁ := le_trans inf_le_left hU₁_L₁
  have hS_L₂ : S ≤ L₂ := inf_le_left
  have : DiscreteTopology I :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L₁) (ℒ' := I) hI_L₁
  have : DiscreteTopology S :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' :=
      S) (le_trans hS_L₂ hL₂)
  rcases potential_submodular R L₂ hU₁_L₂ hU₂_L₂ hpU₁_L₂ hpU₂_L₂ with ⟨hpI_L₂,
    hpS_L₂, hsub⟩
  have hpI_L₁ : Primitive I L₁ := Submission.Filtration.primitive_of_le hpI_L₂ h₁₂ hI_L₁
  have hU₁_le_I : potential R U₁ ≤ potential R I := largestMinimizer_min hR hL₁ hI_L₁ hpI_L₁
  have hS_le_U₂ : potential R S ≤ potential R U₂ := by linarith
  have hS_le : S ≤ U₂ :=
    largestMinimizer_le_of_eq_min hR hL₂ hS_L₂ hpS_L₂ hS_le_U₂
  have hU₁_le_U₂ : U₁ ≤ U₂ := by
    intro x hx
    exact hS_le ⟨hU₁_L₂ hx, mem_realSpan (le_sup_left (a := U₁) (b := U₂) hx)⟩
  exact ⟨hU₁_le_U₂, hpot_le⟩

private theorem smulLattice_inv_cancel {n : ℕ} {R : ℝ} (hR : R ≠ 0)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    smulLattice R (smulLattice R⁻¹ M) = M := by
  rw [Submission.Filtration.smulLattice_mul, mul_inv_cancel₀ hR,
    Submission.Filtration.smulLattice_one]

private theorem determinant_ge_one_of_closure {n : ℕ} {s : ℝ} (hs : 0 < s)
    {L M₀ M : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    [DiscreteTopology L] [DiscreteTopology M₀] [DiscreteTopology M]
    [DiscreteTopology (Submission.Filtration.primitiveClosure L M₀)]
    (hle : M₀ ≤ L) (hM : M = smulLattice s M₀)
    (hlog : 0 ≤ Real.log (determinant
      (smulLattice s (Submission.Filtration.primitiveClosure L M₀)))) :
    1 ≤ determinant M := by
  let C := Submission.Filtration.primitiveClosure L M₀
  have hdetC : 1 ≤ determinant (smulLattice s C) :=
    (Real.log_le_log_iff zero_lt_one
      (Submission.Uncrossing.det_pos (L := smulLattice s C))).1 (by simpa using hlog)
  have hrank := Submission.Filtration.finrank_closure_eq hle
  calc
    1 ≤ determinant (smulLattice s C) := hdetC
    _ = s ^ Module.finrank ℤ M₀ * determinant C := by
      rw [Submission.Filtration.det_smulLattice_pos s hs C, hrank]
    _ ≤ s ^ Module.finrank ℤ M₀ * determinant M₀ :=
      mul_le_mul_of_nonneg_left (Submission.Filtration.det_closure_le_det hle) (pow_nonneg hs.le _)
    _ = determinant M := by
      rw [Submission.Uncrossing.det_eq_of_eq hM, Submission.Filtration.det_smulLattice_pos s hs M₀]

/-- The lattice `R⁻¹ Q`, where `Q` is the projection of `L` orthogonal to the span of
`U_R(L)`. -/
@[expose]
noncomputable def scaledQuot {n : ℕ} (R : ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  smulLattice R⁻¹ (quotLattice L (realSpan (largestMinimizer R L)))

/-- The dual of the largest minimizer `U_R(L)` in its span, scaled by `R`. -/
@[expose]
noncomputable def dualScaled {n : ℕ} (R : ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hR : 1 < R) (hL : L ≤ ZVec n) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  let _ : DiscreteTopology (largestMinimizer R L) := largestMinimizer_discrete hR hL
  smulLattice R (HadamardCount.LatticePoints.dualInSpan (largestMinimizer R L))

theorem dualScaled_discrete {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n) :
    DiscreteTopology (dualScaled R L hR hL) := by
  have : DiscreteTopology (largestMinimizer R L) := largestMinimizer_discrete hR hL
  unfold dualScaled
  exact Submission.Filtration.discrete_smulLattice_inst R _

/-- The lattice `R⁻¹ Q` is weakly stable: every sublattice has covolume at least `1`. -/
theorem scaledQuot_stable {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hM : M ≤ scaledQuot R L)
    [DiscreteTopology M] :
    1 ≤ ReverseMinkowski.determinant M := by
  classical
  let U := largestMinimizer R L
  let S := realSpan U
  let Λ := quotLattice L S
  have : DiscreteTopology L :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L) hL
  have : DiscreteTopology U := largestMinimizer_discrete hR hL
  have hU_le : U ≤ L := largestMinimizer_le hR hL
  have hpU : Primitive U L := largestMinimizer_primitive hR hL
  have : DiscreteTopology Λ :=
    Commons.Lattice.Discrete.discreteTopology_quotLattice (ℒ' := U) (ℒ := L) S rfl hpU
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  let M₀ := smulLattice R M
  have hM₀_le : M₀ ≤ Λ := by
    calc
      smulLattice R M ≤ smulLattice R (scaledQuot R L) :=
        Submission.Filtration.smulLattice_mono R hM
      _ = smulLattice R (smulLattice R⁻¹ Λ) := rfl
      _ = Λ := smulLattice_inv_cancel hR_ne Λ
  have : DiscreteTopology M₀ :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := Λ) (ℒ' := M₀) hM₀_le
  let M' := Submission.Filtration.primitiveClosure Λ M₀
  have hM'_le : M' ≤ Λ := inf_le_left
  have hpM' : Primitive M' Λ := Submission.Filtration.closure_primitive hM₀_le
  have : DiscreteTopology M' :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := Λ) (ℒ' := M') hM'_le
  let L'' := Submission.Filtration.interLattice L S M'
  have hL''_le : L'' ≤ L := Submission.Filtration.interLattice_le L S M'
  have : DiscreteTopology L'' :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := L) (ℒ' := L'') hL''_le
  have hpL'' : Primitive L'' L := by
    intro x
    constructor
    · intro hx
      exact ⟨hL''_le hx, mem_realSpan hx⟩
    · rintro ⟨hxL, hxSpan⟩
      refine ⟨hxL, ?_⟩
      have hproj_mem : Submission.Uncrossing.projMap S x ∈ realSpan M' := by
        have h1 : Submission.Uncrossing.projMap S x ∈
            realSpan (L''.map (Submission.Uncrossing.projMap S)) := by
          rw [Submission.Uncrossing.realSpan_map_proj]
          exact Submodule.mem_map_of_mem hxSpan
        rwa [Submission.Filtration.map_interLattice_eq L S hM'_le] at h1
      have hproj_Λ : Submission.Uncrossing.projMap S x ∈ Λ :=
        Submodule.mem_map.mpr ⟨x, hxL, rfl⟩
      exact (hpM' _).mpr ⟨hproj_Λ, hproj_mem⟩
  have hpot_le := largestMinimizer_min hR hL hL''_le hpL''
  have hdet_mul := Submission.Filtration.det_intermediate_mul S rfl hpU hM'_le
  have hU_L'' : U ≤ L'' := Submission.Filtration.le_interLattice_of_primitive S rfl hpU
  have hpU_L'' : Primitive U L'' := Submission.Filtration.primitive_of_le hpU hL''_le hU_L''
  have hq_L'' : quotLattice L'' S = M' := Submission.Filtration.map_interLattice_eq L S hM'_le
  have hfin_add := Submission.Filtration.finrank_eq_add_finrank_quotLattice hU_L'' S rfl hpU_L''
  have hfin_eq : Module.finrank ℤ (quotLattice L'' S) = Module.finrank ℤ M' :=
    Submission.Filtration.finrank_eq_of_eq hq_L''
  rw [hfin_eq] at hfin_add
  have hdetU_pos : 0 < ReverseMinkowski.determinant U := Submission.Uncrossing.det_pos (L := U)
  have hdetM'_pos : 0 < ReverseMinkowski.determinant M' := Submission.Uncrossing.det_pos (L := M')
  have hdet_log : Real.log (ReverseMinkowski.determinant L'') =
      Real.log (ReverseMinkowski.determinant U) + Real.log (ReverseMinkowski.determinant M') := by
    rw [hdet_mul, Real.log_mul hdetU_pos.ne' hdetM'_pos.ne']
  have hfin_real : (Module.finrank ℤ L'' : ℝ) =
      (Module.finrank ℤ U : ℝ) + (Module.finrank ℤ M' : ℝ) := by
    exact_mod_cast hfin_add
  have hM'_pot : 0 ≤ Real.log (ReverseMinkowski.determinant M') - (Module.finrank ℤ M' :
    ℝ) * Real.log R := by
    have hpot_diff : 0 ≤ potential R L'' - potential R U := sub_nonneg.mpr hpot_le
    unfold potential at hpot_diff
    rw [hdet_log, hfin_real] at hpot_diff
    linarith
  have hdet_scaled : ReverseMinkowski.determinant (smulLattice R⁻¹ M') =
      R⁻¹ ^ (Module.finrank ℤ M') * ReverseMinkowski.determinant M' :=
    Submission.Filtration.det_smulLattice_pos R⁻¹ hRinv_pos M'
  have hlog_scaled : 0 ≤ Real.log (ReverseMinkowski.determinant (smulLattice R⁻¹ M')) := by
    rw [hdet_scaled, Real.log_mul (pow_ne_zero _ hRinv_pos.ne') hdetM'_pos.ne', Real.log_pow,
      Real.log_inv]
    linarith
  refine determinant_ge_one_of_closure hRinv_pos hM₀_le ?_ hlog_scaled
  simpa only [inv_inv] using (smulLattice_inv_cancel (inv_ne_zero hR_ne) M).symm

/-- The dual of `U_R(L)` in its span, scaled by `R`, is weakly stable.
Every sublattice of this scaled dual has covolume at least `1`. -/
theorem dualScaled_stable {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L ≤ ZVec n)
    (N : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hN : N ≤ dualScaled R L hR hL)
    [DiscreteTopology N] :
    1 ≤ ReverseMinkowski.determinant N := by
  classical
  let U := largestMinimizer R L
  have : DiscreteTopology L :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := ZVec n) (ℒ' := L) hL
  have : DiscreteTopology U := largestMinimizer_discrete hR hL
  let U_dual := HadamardCount.LatticePoints.dualInSpan U
  have hU_le : U ≤ L := largestMinimizer_le hR hL
  have hpU : Primitive U L := largestMinimizer_primitive hR hL
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hR_ne : R ≠ 0 := hR_pos.ne'
  let N₀ := smulLattice R⁻¹ N
  have hN₀_le : N₀ ≤ U_dual := by
    calc
      smulLattice R⁻¹ N ≤ smulLattice R⁻¹ (dualScaled R L hR hL) :=
          Submission.Filtration.smulLattice_mono R⁻¹ hN
      _ = smulLattice R⁻¹ (smulLattice R U_dual) := by simp only [dualScaled, U, U_dual]
      _ = U_dual := by simpa only [inv_inv] using smulLattice_inv_cancel (inv_ne_zero hR_ne) U_dual
  have : DiscreteTopology N₀ :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := U_dual) (ℒ' := N₀) hN₀_le
  let N' := Submission.Filtration.primitiveClosure U_dual N₀
  have hN'_le : N' ≤ U_dual := inf_le_left
  have hpN' : Primitive N' U_dual := Submission.Filtration.closure_primitive hN₀_le
  have : DiscreteTopology N' :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := U_dual) (ℒ' := N') hN'_le
  rcases HadamardCount.LatticePoints.dual_coarea_det U N' hpN' with ⟨hpK, hfin_add, hdet_co⟩
  let K := U ⊓ (realSpan N')ᗮ.restrictScalars ℤ
  have hK_U : K ≤ U := inf_le_left
  have hK_L : K ≤ L := le_trans hK_U hU_le
  have : DiscreteTopology K :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := U) (ℒ' := K) hK_U
  have hpK_L : Primitive K L := primitive_trans hpK hpU
  have hpot_le := largestMinimizer_min hR hL hK_L hpK_L
  have hdetU_pos : 0 < ReverseMinkowski.determinant U := Submission.Uncrossing.det_pos (L := U)
  have hdetK_pos : 0 < ReverseMinkowski.determinant K := Submission.Uncrossing.det_pos (L := K)
  have hdetN'_pos : 0 < ReverseMinkowski.determinant N' := Submission.Uncrossing.det_pos (L := N')
  have hfin_real : (Module.finrank ℤ N' : ℝ) + (Module.finrank ℤ K : ℝ) =
      (Module.finrank ℤ U : ℝ) := by
    exact_mod_cast hfin_add
  have hdet_log : Real.log (ReverseMinkowski.determinant N') =
      Real.log (ReverseMinkowski.determinant K) - Real.log (ReverseMinkowski.determinant U) := by
    rw [hdet_co, Real.log_div hdetK_pos.ne' hdetU_pos.ne']
  have hdet_scaled : ReverseMinkowski.determinant (smulLattice R N') =
      R ^ (Module.finrank ℤ N') * ReverseMinkowski.determinant N' :=
    Submission.Filtration.det_smulLattice_pos R hR_pos N'
  have hlog_scaled : 0 ≤ Real.log (ReverseMinkowski.determinant (smulLattice R N')) := by
    rw [hdet_scaled, Real.log_mul (pow_ne_zero _ hR_ne) hdetN'_pos.ne', Real.log_pow, hdet_log]
    have hpot_diff : 0 ≤ potential R K - potential R U := sub_nonneg.mpr hpot_le
    unfold potential at hpot_diff
    have hmul : (Module.finrank ℤ N' : ℝ) * Real.log R =
        ((Module.finrank ℤ U : ℝ) - (Module.finrank ℤ K : ℝ)) * Real.log R := by
      rw [← hfin_real]
      ring
    linarith
  exact determinant_ge_one_of_closure hR_pos hN₀_le
    (smulLattice_inv_cancel hR_ne N).symm hlog_scaled

/-- For `R > 1` and a saturated inclusion `L₁ ≤ L ≤ ℤⁿ`, let `U₁` and `U` be the
respective largest minimizers. The vectors of `dualScaled R L hR hL` orthogonal to
`U₁` form a lattice of rank `rank U - rank U₁` and covolume `exp (P_R(U₁) - P_R(U))`.
If `L₁ = L ∩ x⊥` for an integer row `x`, this lattice contains `R π_U(x)`. -/
theorem dual_drop_det {n : ℕ} {R : ℝ} (hR : 1 < R)
    {L₁ L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hL : L ≤ ZVec n) (h₁₂ : L₁ ≤ L) (hp₁₂ : Primitive L₁ L) :
    let U := largestMinimizer R L
    let U₁ := largestMinimizer R L₁
    let A := dualScaled R L hR hL
    let Mx := A ⊓ (realSpan U₁)ᗮ.restrictScalars ℤ
    have : DiscreteTopology U := largestMinimizer_discrete hR hL
    have : DiscreteTopology U₁ := largestMinimizer_discrete hR (le_trans h₁₂ hL)
    have : DiscreteTopology A := dualScaled_discrete hR hL
    have : DiscreteTopology Mx :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := A) (ℒ' := Mx) inf_le_left
    Module.finrank ℤ Mx = Module.finrank ℤ U - Module.finrank ℤ U₁ ∧
    ReverseMinkowski.determinant Mx = Real.exp (potential R U₁ - potential R U) ∧
    (∀ x : Fin n → ℤ, L₁ = stepLattice L x →
      R • (realSpan U).starProjection (rowVec x) ∈ Mx) := by
  classical
  have hL₁ : L₁ ≤ ZVec n := le_trans h₁₂ hL
  let U := largestMinimizer R L
  let U₁ := largestMinimizer R L₁
  let A := dualScaled R L hR hL
  let Mx := A ⊓ (realSpan U₁)ᗮ.restrictScalars ℤ
  have : DiscreteTopology U := largestMinimizer_discrete hR hL
  have : DiscreteTopology U₁ := largestMinimizer_discrete hR hL₁
  have : DiscreteTopology A := dualScaled_discrete hR hL
  have : DiscreteTopology Mx :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := A) (ℒ' := Mx) inf_le_left
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hU₁_U : U₁ ≤ U := (largestMinimizer_le_of_primitive hR hL h₁₂ hp₁₂).1
  have hpU₁_L : Primitive U₁ L := primitive_trans (largestMinimizer_primitive hR hL₁) hp₁₂
  have hpU₁_U : Primitive U₁ U :=
    Submission.Filtration.primitive_of_le hpU₁_L (largestMinimizer_le hR hL) hU₁_U
  let N := HadamardCount.LatticePoints.dualInSpan U ⊓ (realSpan U₁)ᗮ.restrictScalars ℤ
  have : DiscreteTopology N :=
    Commons.Lattice.Discrete.discreteTopology_of_le (n := n)
      (ℒ := HadamardCount.LatticePoints.dualInSpan U) (ℒ' := N) inf_le_left
  rcases HadamardCount.LatticePoints.dual_coarea_det_orth U U₁ hpU₁_U with ⟨_, hfin_add, hdet_co⟩
  have hMx_eq : Mx = smulLattice R N := by
    ext v
    simp only [Mx, A, dualScaled, N, Submodule.mem_inf, mem_smulLattice]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hv_orth⟩
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      change w ∈ (realSpan U₁)ᗮ
      have hdiv : w = R⁻¹ • (R • w) := by rw [smul_smul, inv_mul_cancel₀ hR_ne, one_smul]
      rw [hdiv]
      exact Submodule.smul_mem _ R⁻¹ hv_orth
    · rintro ⟨w, ⟨hw, hw_orth⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      change R • w ∈ (realSpan U₁)ᗮ
      exact Submodule.smul_mem _ R hw_orth
  have hfin_Mx : Module.finrank ℤ Mx = Module.finrank ℤ N := by
    rw [hMx_eq]
    exact Submission.Filtration.finrank_smulLattice R hR_ne N
  have hfin_res : Module.finrank ℤ Mx = Module.finrank ℤ U - Module.finrank ℤ U₁ := by
    rw [hfin_Mx]
    exact Nat.eq_sub_of_add_eq hfin_add
  have hdet_Mx : ReverseMinkowski.determinant Mx =
      R ^ (Module.finrank ℤ N) * ReverseMinkowski.determinant N := by
    rw [Submission.Uncrossing.det_eq_of_eq hMx_eq]
    exact Submission.Filtration.det_smulLattice_pos R hR_pos N
  have hdet_exp : ReverseMinkowski.determinant Mx = Real.exp (potential R U₁ - potential R U) :=
    by
    have hdetU₁_pos : 0 < ReverseMinkowski.determinant U₁ :=
      Submission.Uncrossing.det_pos (L := U₁)
    have hdetU_pos : 0 < ReverseMinkowski.determinant U := Submission.Uncrossing.det_pos (L := U)
    have hdetN_pos : 0 < ReverseMinkowski.determinant N := Submission.Uncrossing.det_pos (L := N)
    have hdetMx_pos : 0 < ReverseMinkowski.determinant Mx := Submission.Uncrossing.det_pos (L := Mx)
    apply Real.log_injOn_pos hdetMx_pos (Real.exp_pos _)
    rw [Real.log_exp, hdet_Mx, Real.log_mul (pow_ne_zero _ hR_ne) hdetN_pos.ne', Real.log_pow,
      hdet_co, Real.log_div hdetU₁_pos.ne' hdetU_pos.ne']
    have hfin_real : (Module.finrank ℤ N : ℝ) + (Module.finrank ℤ U₁ : ℝ) =
        (Module.finrank ℤ U : ℝ) := by
      exact_mod_cast hfin_add
    have hmul : (Module.finrank ℤ N : ℝ) * Real.log R =
        ((Module.finrank ℤ U : ℝ) - (Module.finrank ℤ U₁ : ℝ)) * Real.log R := by
      rw [← hfin_real]
      ring
    unfold potential
    linarith
  refine ⟨hfin_res, hdet_exp, ?_⟩
  intro x hL₁_eq
  have hproj_dual :
      (realSpan U).starProjection (rowVec x) ∈ HadamardCount.LatticePoints.dualInSpan U := by
    refine (HadamardCount.LatticePoints.mem_dualInSpan_iff U _).2 ⟨?_, ?_⟩
    · exact Submodule.starProjection_apply_mem (realSpan U) (rowVec x)
    · intro y hy
      have hy_Z : y ∈ ZVec n := hL ((largestMinimizer_le hR hL) hy)
      rcases (mem_ZVec_iff y).1 hy_Z with ⟨ry, rfl⟩
      refine ⟨∑ j : Fin n, x j * ry j, ?_⟩
      have horth : ⟪(realSpan U)ᗮ.starProjection (rowVec x), rowVec ry⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal (realSpan U) _).1
          (Submodule.starProjection_apply_mem (realSpan U)ᗮ (rowVec x)) _ (mem_realSpan hy)
      have hdecomp := proj_decomp (realSpan U) (rowVec x)
      have hinner_eq : ⟪(realSpan U).starProjection (rowVec x), rowVec ry⟫_ℝ =
          ⟪rowVec x, rowVec ry⟫_ℝ := by
        calc
          ⟪(realSpan U).starProjection (rowVec x), rowVec ry⟫_ℝ
              = ⟪(realSpan U).starProjection (rowVec x), rowVec ry⟫_ℝ +
                  ⟪(realSpan U)ᗮ.starProjection (rowVec x), rowVec ry⟫_ℝ := by
                    rw [horth, add_zero]
          _ = ⟪(realSpan U).starProjection (rowVec x) + (realSpan U)ᗮ.starProjection (rowVec x),
                rowVec ry⟫_ℝ := (inner_add_left _ _ _).symm
          _ = ⟪rowVec x, rowVec ry⟫_ℝ := by rw [← hdecomp]
      rw [hinner_eq, rowVec_inner]
      push_cast
      rfl
  have hproj_orth : (realSpan U).starProjection (rowVec x) ∈ (realSpan U₁)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hU₁_orth : realSpan U₁ ≤ (Submodule.span ℝ {rowVec x})ᗮ := by
      rw [realSpan, Submodule.span_le]
      intro z hz
      have hzL₁ : z ∈ stepLattice L x := hL₁_eq ▸ (largestMinimizer_le hR hL₁ hz)
      exact hzL₁.2
    have hy_orth_x : y ∈ (Submodule.span ℝ {rowVec x})ᗮ := hU₁_orth hy
    have hxy0 : ⟪rowVec x, y⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hy_orth_x (rowVec x)
        (Submodule.subset_span (Set.mem_singleton _))
    have hy_U : y ∈ realSpan U :=
      Submission.Uncrossing.realSpan_mono hU₁_U hy
    have horth : ⟪(realSpan U)ᗮ.starProjection (rowVec x), y⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (realSpan U) _).1
        (Submodule.starProjection_apply_mem (realSpan U)ᗮ (rowVec x)) y hy_U
    have hdecomp := proj_decomp (realSpan U) (rowVec x)
    calc
      ⟪y, (realSpan U).starProjection (rowVec x)⟫_ℝ
          = ⟪(realSpan U).starProjection (rowVec x), y⟫_ℝ := real_inner_comm _ _
      _ = ⟪(realSpan U).starProjection (rowVec x), y⟫_ℝ +
            ⟪(realSpan U)ᗮ.starProjection (rowVec x), y⟫_ℝ := by rw [horth, add_zero]
      _ = ⟪rowVec x, y⟫_ℝ := by rw [← inner_add_left, ← hdecomp]
      _ = 0 := hxy0
  change R • (realSpan U).starProjection (rowVec x) ∈ Mx
  rw [hMx_eq]
  exact mem_smulLattice.mpr ⟨_, ⟨hproj_dual, hproj_orth⟩, rfl⟩

end LargestMinimizer

end HadamardCount.SingleScale
