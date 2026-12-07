/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Submission.QuotientLattice
import HadamardCount.LatticePoints.DualInSpan
import HadamardCount.LatticePoints.Sublattices
import Submission.Filtration

/-!
# Reverse Minkowski bounds for one scale

The reverse Minkowski theorem bounds the points of a weakly stable lattice in a
ball. From it come the two counts of Step 2 of the proof of Theorem 3.3: the
tuples of points of translates of a lattice whose scaled copy `R⁻¹ Λ` is weakly
stable, with bounded total squared norm (Step 2(2)), and the short vectors that lie
in a sublattice of rank below `b₀` and covolume at most `e^w` (Step 2(3)). The second
count holds for any radius of vectors that span such sublattices
(`small_sublattice_vectors_ncard_le_of_short_vectors`); Minkowski's second theorem gives
the radius of Step 2(3).
-/

public section

namespace HadamardCount.SingleScale

open Module Real Matrix
open ReverseMinkowski
open Submission.QuotientLattice
open scoped Real BigOperators

section StableBallCount

/-- A discrete lattice meets every closed ball about the origin in a finite set. -/
theorem stable_ball_finite {n : ℕ}
    (A : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology A] (B : ℝ) :
    ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 B).Finite := by
  have hclosed : IsClosed (A : Set (EuclideanSpace ℝ (Fin n))) :=
    @AddSubgroup.isClosed_of_discreteTopology _ _ _ _ _ A.toAddSubgroup inferInstance
  rw [Set.inter_comm]
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_closedBall hclosed

/-- A weakly stable lattice `A` of rank at most `n` has at most `(3/2) exp(π σ² B²)` points
in the closed ball of radius `B` about the origin, where `σ = 10 (log n + 2)`, by the
reverse Minkowski theorem of Regev and Stephens-Davidowitz. -/
theorem stable_ball_ncard_le {n : ℕ}
    (A : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology A]
    (hrank : Module.finrank ℤ A ≤ n)
    (hstab : ∀ A' (_hA' : A' ≤ A) [DiscreteTopology A'], determinant A' ≥ 1)
    (B : ℝ) :
    let σ : ℝ := 10 * (Real.log (n : ℝ) + 2)
    (((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 B).ncard : ℝ) ≤
      (3 / 2 : ℝ) * Real.exp (Real.pi * σ ^ 2 * B ^ 2) := by
  dsimp only
  let σ : ℝ := 10 * (Real.log (n : ℝ) + 2)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by
    rcases n with _ | k
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)
  have hσ_pos : 0 < σ := by
    dsimp [σ]
    linarith
  have hs_pos : 0 < 1 / σ := one_div_pos.mpr hσ_pos
  have hshift := HadamardCount.LatticePoints.translate_ball_ncard_le_gaussianMass
    A 0 0 B (1 / σ) hs_pos
  have hset : {x : EuclideanSpace ℝ (Fin n) | x - 0 ∈ A} ∩ Metric.closedBall 0 B =
      (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 B := by
    ext x
    simp
  rw [hset] at hshift
  have hrho := HadamardCount.LatticePoints.gaussianMass_le_three_halves_of_sublattice_of_le
    A hrank hstab
  have hexp_eq : Real.exp (Real.pi * B ^ 2 / (1 / σ) ^ 2) =
      Real.exp (Real.pi * σ ^ 2 * B ^ 2) := by
    congr 1
    field_simp [hσ_pos.ne']
  rw [hexp_eq] at hshift
  calc
    (((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 B).ncard : ℝ)
        ≤ Real.exp (Real.pi * σ ^ 2 * B ^ 2) * ρ (1 / σ) A := hshift
    _ ≤ Real.exp (Real.pi * σ ^ 2 * B ^ 2) * (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hrho (Real.exp_pos _).le
    _ = (3 / 2 : ℝ) * Real.exp (Real.pi * σ ^ 2 * B ^ 2) := mul_comm _ _

/-- If `R⁻¹ Λ` is weakly stable, the tuples `(y₁, …, y_t)` with `yᵢ - cᵢ ∈ Λ` for every `i`
and `∑ ‖yᵢ‖² ≤ E_tot` form a finite set with at most `(3/2)^t exp(π σ² E_tot / R²)`
elements (Step 2(2) of the proof of Theorem 3.3). -/
theorem product_translate_lattice_ncard_le {n t : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ]
    (hrank : Module.finrank ℤ Λ ≤ n)
    {R : ℝ} (hR : 0 < R)
    (hstab : ∀ M (_hM : M ≤ smulLattice R⁻¹ Λ) [DiscreteTopology M], determinant M ≥ 1)
    (c : Fin t → EuclideanSpace ℝ (Fin n)) (E_tot : ℝ) :
    let ℬ : Set (Fin t → EuclideanSpace ℝ (Fin n)) :=
      {y | (∀ i : Fin t, y i - c i ∈ Λ) ∧ ∑ i : Fin t, ‖y i‖ ^ 2 ≤ E_tot}
    let σ : ℝ := 10 * (Real.log (n : ℝ) + 2)
    ℬ.Finite ∧
    (ℬ.ncard : ℝ) ≤ (3 / 2 : ℝ) ^ t * Real.exp (Real.pi * σ ^ 2 * E_tot / R ^ 2) := by
  classical
  dsimp only
  let E := EuclideanSpace ℝ (Fin n)
  let ℬ : Set (Fin t → E) :=
    {y | (∀ i : Fin t, y i - c i ∈ Λ) ∧ ∑ i : Fin t, ‖y i‖ ^ 2 ≤ E_tot}
  let σ : ℝ := 10 * (Real.log (n : ℝ) + 2)
  let B_i : Fin t → Set E :=
    fun i => {x : E | x - c i ∈ Λ} ∩ Metric.closedBall 0 (Real.sqrt E_tot)
  have hfin_i : ∀ i : Fin t, (B_i i).Finite := fun i =>
    HadamardCount.LatticePoints.translate_ball_finite Λ (c i) 0 (Real.sqrt E_tot)
  have hsub_pi : ℬ ⊆ Set.univ.pi B_i := by
    intro y hy i _
    refine ⟨hy.1 i, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq_le : ‖y i‖ ^ 2 ≤ E_tot := by
      have hsingle : ‖y i‖ ^ 2 ≤ ∑ j : Fin t, ‖y j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i)
      exact le_trans hsingle hy.2
    calc
      ‖y i‖ = Real.sqrt (‖y i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt E_tot := Real.sqrt_le_sqrt hsq_le
  have hfin_pi : (Set.univ.pi B_i).Finite :=
    Set.Finite.pi hfin_i
  have hfin_ℬ : ℬ.Finite := hfin_pi.subset hsub_pi
  refine ⟨hfin_ℬ, ?_⟩
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by
    rcases n with _ | k
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)
  have hσ_pos : 0 < σ := by
    dsimp [σ]
    linarith
  let s : ℝ := R / σ
  have hs_pos : 0 < s := div_pos hR hσ_pos
  have hpt : ∀ y ∈ hfin_ℬ.toFinset,
      Real.exp (-Real.pi * E_tot / s ^ 2) ≤
        ∏ i : Fin t, Real.exp (-Real.pi * ‖y i‖ ^ 2 / s ^ 2) := by
    intro y hy
    have hyℬ : y ∈ ℬ := (Set.Finite.mem_toFinset hfin_ℬ).1 hy
    rw [← Real.exp_sum]
    rw [Real.exp_le_exp]
    have hsum_eq : (∑ i : Fin t, -Real.pi * ‖y i‖ ^ 2 / s ^ 2) =
        -Real.pi * (∑ i : Fin t, ‖y i‖ ^ 2) / s ^ 2 := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [hsum_eq]
    have hcoef : 0 ≤ Real.pi / s ^ 2 := (div_pos Real.pi_pos (sq_pos_of_ne_zero hs_pos.ne')).le
    have hmul := mul_le_mul_of_nonneg_left hyℬ.2 hcoef
    calc
      -Real.pi * E_tot / s ^ 2 = -(Real.pi / s ^ 2 * E_tot) := by ring
      _ ≤ -(Real.pi / s ^ 2 * ∑ i : Fin t, ‖y i‖ ^ 2) := by linarith
      _ = -Real.pi * (∑ i : Fin t, ‖y i‖ ^ 2) / s ^ 2 := by ring
  have hsum_ℬ : (hfin_ℬ.toFinset.card : ℝ) * Real.exp (-Real.pi * E_tot / s ^ 2) ≤
      ∑ y ∈ hfin_ℬ.toFinset, ∏ i : Fin t, Real.exp (-Real.pi * ‖y i‖ ^ 2 / s ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hpt
  let piFin : Finset (Fin t → E) := Fintype.piFinset (fun i => (hfin_i i).toFinset)
  have hsub_fin : hfin_ℬ.toFinset ⊆ piFin := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro i
    exact (Set.Finite.mem_toFinset (hfin_i i)).2 (hsub_pi ((Set.Finite.mem_toFinset hfin_ℬ).1 hy)
      i (Set.mem_univ i))
  have hsum_pi :
      (∑ y ∈ hfin_ℬ.toFinset, ∏ i : Fin t, Real.exp (-Real.pi * ‖y i‖ ^ 2 / s ^ 2)) ≤
        ∑ y ∈ piFin, ∏ i : Fin t, Real.exp (-Real.pi * ‖y i‖ ^ 2 / s ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_fin
      (fun y _ _ => Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le))
  have hprod_sum :
      (∑ y ∈ piFin, ∏ i : Fin t, Real.exp (-Real.pi * ‖y i‖ ^ 2 / s ^ 2)) =
        ∏ i : Fin t, ∑ x ∈ (hfin_i i).toFinset, Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2) :=
          by
    have h1 : ∏ i : Fin t, ∑ x ∈ (hfin_i i).toFinset,
      Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2) =
        ∏ i : Fin t, ∑ x : ((hfin_i i).toFinset),
          Real.exp (-Real.pi * ‖(x : E)‖ ^ 2 / s ^ 2) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      exact (Finset.sum_coe_sort ((hfin_i i).toFinset)
        (fun x => Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2))).symm
    rw [h1, Fintype.prod_sum]
    symm
    refine Finset.sum_bij (fun (g : ∀ i : Fin t, (hfin_i i).toFinset) _ i => (g i : E))
      ?_ ?_ ?_ ?_
    · intro g _
      exact Fintype.mem_piFinset.mpr (fun i => (g i).2)
    · intro g₁ _ g₂ _ h
      exact funext (fun i => Subtype.ext (congrFun h i))
    · intro y hy
      have hy' := Fintype.mem_piFinset.mp hy
      exact ⟨fun i => ⟨y i, hy' i⟩, Finset.mem_univ _, rfl⟩
    · intro g _
      rfl
  have hfactor_le : ∀ i : Fin t,
      (∑ x ∈ (hfin_i i).toFinset, Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)) ≤ ρ s Λ := by
    intro i
    let f_i : Λ → E := fun z => (z : E) + c i
    have hf_inj : Function.Injective f_i := by
      intro z₁ z₂ hEq
      exact Subtype.ext (add_right_cancel hEq)
    let S_i : Finset Λ := (hfin_i i).toFinset.preimage f_i (hf_inj.injOn)
    have hmap_eq : S_i.image f_i = (hfin_i i).toFinset := by
      ext x
      simp only [S_i, Finset.mem_image, Finset.mem_preimage, Set.Finite.mem_toFinset, f_i]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        have hxB : x ∈ B_i i := hx
        refine ⟨⟨x - c i, hxB.1⟩, ?_, sub_add_cancel x (c i)⟩
        simpa [sub_add_cancel] using hxB
    have hsum_img :
        (∑ x ∈ (hfin_i i).toFinset, Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)) =
          ∑ z ∈ S_i, Real.exp (-Real.pi * ‖(z : E) - (-c i)‖ ^ 2 / s ^ 2) := by
      rw [← hmap_eq, Finset.sum_image (fun z₁ _ z₂ _ h => hf_inj h)]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      simp [f_i, sub_neg_eq_add]
    rw [hsum_img]
    have htsum := Summable.sum_le_tsum S_i (fun _ _ => (Real.exp_pos _).le)
      (HadamardCount.LatticePoints.summable_translate_gaussianMass Λ hs_pos.ne' (-c i))
    exact le_trans htsum
      (HadamardCount.LatticePoints.translate_mass_le_of_sublattice Λ hs_pos (-c i))
  have hrho_scaled : ρ s Λ ≤ (3 / 2 : ℝ) := by
    let Λ' := smulLattice R⁻¹ Λ
    have : DiscreteTopology Λ' := Submission.Filtration.discrete_smulLattice_inst R⁻¹ Λ
    have hfin_Λ' : Module.finrank ℤ Λ' ≤ n := by
      rw [Submission.Filtration.finrank_smulLattice R⁻¹ (inv_ne_zero hR.ne') Λ]
      exact hrank
    have hrho' := HadamardCount.LatticePoints.gaussianMass_le_three_halves_of_sublattice_of_le
      Λ' hfin_Λ' hstab
    let e : Λ ≃ Λ' := smulEquiv R⁻¹ Λ (inv_ne_zero hR.ne')
    have hrho_eq : ρ s Λ = ρ (1 / σ) Λ' := by
      symm
      unfold ρ
      rw [← Equiv.tsum_eq e]
      refine tsum_congr (fun z => ?_)
      have hz_coe : ((e z : Λ') : E) = R⁻¹ • (z : E) := rfl
      change Real.exp (-Real.pi * ‖((e z : Λ') : E)‖ ^ 2 / (1 / σ) ^ 2) =
        Real.exp (-Real.pi * ‖(z : E)‖ ^ 2 / s ^ 2)
      rw [hz_coe, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      congr 1
      dsimp [s]
      field_simp [hR.ne', hσ_pos.ne']
    rw [hrho_eq]
    exact hrho'
  have hprod_bound :
      (∏ i : Fin t, ∑ x ∈ (hfin_i i).toFinset, Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)) ≤
        (3 / 2 : ℝ) ^ t := by
    calc
      (∏ i : Fin t, ∑ x ∈ (hfin_i i).toFinset, Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2))
          ≤ ∏ _i : Fin t, (3 / 2 : ℝ) := by
            exact Finset.prod_le_prod₀
              (fun i _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
              (fun i _ => le_trans (hfactor_le i) hrho_scaled)
      _ = (3 / 2 : ℝ) ^ t := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmain_le : (hfin_ℬ.toFinset.card : ℝ) * Real.exp (-Real.pi * E_tot / s ^ 2) ≤
      (3 / 2 : ℝ) ^ t := by
    calc
      (hfin_ℬ.toFinset.card : ℝ) * Real.exp (-Real.pi * E_tot / s ^ 2)
          ≤ ∑ y ∈ hfin_ℬ.toFinset, ∏ i : Fin t,
            Real.exp (-Real.pi * ‖y i‖ ^ 2 / s ^ 2) := hsum_ℬ
      _ ≤ ∑ y ∈ piFin, ∏ i : Fin t, Real.exp (-Real.pi * ‖y i‖ ^ 2 / s ^ 2) := hsum_pi
      _ = ∏ i : Fin t, ∑ x ∈ (hfin_i i).toFinset, Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2) :=
        hprod_sum
      _ ≤ (3 / 2 : ℝ) ^ t := hprod_bound
  rw [Set.ncard_eq_toFinset_card ℬ hfin_ℬ]
  have hexp_pos : 0 < Real.exp (Real.pi * E_tot / s ^ 2) := Real.exp_pos _
  have hmul_pos := mul_le_mul_of_nonneg_right hmain_le hexp_pos.le
  have hcancel : (hfin_ℬ.toFinset.card : ℝ) * Real.exp (-Real.pi * E_tot / s ^ 2) *
      Real.exp (Real.pi * E_tot / s ^ 2) = (hfin_ℬ.toFinset.card : ℝ) := by
    rw [mul_assoc, ← Real.exp_add,
      show -Real.pi * E_tot / s ^ 2 + Real.pi * E_tot / s ^ 2 = 0 by ring,
      Real.exp_zero, mul_one]
  have hexp_rw : Real.exp (Real.pi * E_tot / s ^ 2) =
      Real.exp (Real.pi * σ ^ 2 * E_tot / R ^ 2) := by
    congr 1
    dsimp [s]
    field_simp [hR.ne', hσ_pos.ne']
  rw [hcancel, hexp_rw] at hmul_pos
  exact hmul_pos

theorem ncard_iUnion_le_sum {α ι : Type*} [Fintype ι]
    (f : ι → Set α) (hf : ∀ i, (f i).Finite) :
    (⋃ i, f i).ncard ≤ ∑ i : ι, (f i).ncard := by
  classical
  have hfinU : (⋃ i, f i).Finite := Set.finite_iUnion hf
  have hsub : hfinU.toFinset ⊆ Finset.univ.biUnion (fun i => (hf i).toFinset) := by
    intro x hx
    rw [Set.Finite.mem_toFinset, Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (Set.Finite.mem_toFinset (hf i)).2 hi⟩
  calc
    (⋃ i, f i).ncard = hfinU.toFinset.card := Set.ncard_eq_toFinset_card _ hfinU
    _ ≤ (Finset.univ.biUnion (fun i => (hf i).toFinset)).card := Finset.card_le_card hsub
    _ ≤ ∑ i : ι, (hf i).toFinset.card := Finset.card_biUnion_le
    _ = ∑ i : ι, (f i).ncard :=
        Finset.sum_congr rfl (fun i _ => (Set.ncard_eq_toFinset_card _ (hf i)).symm)

/-- The size of a finite cover times a uniform bound on its parts bounds the covered set. -/
theorem ncard_le_of_bounded_cover {α ι : Type*} [Fintype ι] {s : Set α}
    (piece : ι → Set α) (hcover : s ⊆ ⋃ p, piece p)
    {bound : ℝ} (hp : ∀ p, (piece p).Finite ∧ ((piece p).ncard : ℝ) ≤ bound) :
    (s.ncard : ℝ) ≤ (Fintype.card ι : ℝ) * bound := by
  have hsum : s.ncard ≤ ∑ p, (piece p).ncard :=
    (Set.ncard_le_ncard hcover (Set.finite_iUnion fun p => (hp p).1)).trans
      (ncard_iUnion_le_sum _ fun p => (hp p).1)
  calc
    (s.ncard : ℝ) ≤ ∑ p, ((piece p).ncard : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _p : ι, bound := Finset.sum_le_sum (fun p _ => (hp p).2)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The short vectors lying in a sublattice of rank below `k` and covolume at most `e^w`. -/
@[expose]
def shortSublatticeVectors {n : ℕ} (A : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology A] (k : ℕ) (w r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {f ∈ (A : Set (EuclideanSpace ℝ (Fin n))) | ‖f‖ ≤ r ∧
    ∃ (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hM : M ≤ A),
      f ∈ M ∧ Module.finrank ℤ M < k ∧
      @ReverseMinkowski.determinant n M
        (Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := A) (ℒ' := M) hM) ≤
        Real.exp w}

/-- In a weakly stable lattice `A` of rank at most `n`, suppose that every sublattice `M` of
positive rank below `b₀` and covolume at most `e^w` contains `rank M` linearly independent
vectors of norm at most `L`. The count covers vectors of norm at most `R_row` in sublattices
of rank below `b₀` and covolume at most `e^w`. This includes rank zero when it meets those bounds.
This finite set has at most `b₀ C_ball^{b₀} (4 N_row + 2)^{b₀}` elements. Each vector lies in
the span of at most `b₀ - 1` points of `A` of norm at most `L`. The number of such points is
at most `C_ball = (3/2) exp(π σ² L²)`. -/
theorem small_sublattice_vectors_ncard_le_of_short_vectors {n : ℕ}
    (A : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology A]
    (hrank : Module.finrank ℤ A ≤ n)
    (hstab : ∀ A' (_hA' : A' ≤ A) [DiscreteTopology A'], determinant A' ≥ 1)
    {b₀ : ℕ} {w R_row L : ℝ}
    (hshort : ∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M], M ≤ A →
      0 < Module.finrank ℤ M → Module.finrank ℤ M < b₀ → determinant M ≤ Real.exp w →
      ∃ u : Fin (Module.finrank ℤ M) → EuclideanSpace ℝ (Fin n),
        (∀ j, u j ∈ M) ∧ LinearIndependent ℝ u ∧ ∀ j, ‖u j‖ ≤ L) :
    let ℱ : Set (EuclideanSpace ℝ (Fin n)) := shortSublatticeVectors A b₀ w R_row
    let σ : ℝ := 10 * (Real.log (n : ℝ) + 2)
    let C_ball : ℝ := (3 / 2 : ℝ) * Real.exp (Real.pi * σ ^ 2 * L ^ 2)
    let N_row : ℕ := Nat.ceil R_row + 1
    ℱ.Finite ∧
    (ℱ.ncard : ℝ) ≤ (b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀ := by
  classical
  dsimp only
  let E := EuclideanSpace ℝ (Fin n)
  let ℱ : Set E := shortSublatticeVectors A b₀ w R_row
  let σ : ℝ := 10 * (Real.log (n : ℝ) + 2)
  let C_ball : ℝ := (3 / 2 : ℝ) * Real.exp (Real.pi * σ ^ 2 * L ^ 2)
  let N_row : ℕ := Nat.ceil R_row + 1
  let BallA : Set E := (A : Set E) ∩ Metric.closedBall 0 L
  have hfin_BallA : BallA.Finite := stable_ball_finite A L
  let _ : Fintype BallA := hfin_BallA.fintype
  have hnorm1 : ∀ v : A, v ≠ 0 → 1 ≤ ‖(v : E)‖ :=
    Submission.LatticeBasics.norm_ge_one_of_all_subdet hstab
  let Piece : (d : Fin b₀) → (Fin d.val → BallA) → Set E := fun d v =>
    ((A ⊓ (Submodule.span ℝ (Set.range (fun j => (v j : E)))).restrictScalars ℤ :
        Submodule ℤ E) : Set E) ∩ Metric.closedBall 0 R_row
  have hPiece_prop : ∀ (d : Fin b₀) (v : Fin d.val → BallA),
      (Piece d v).Finite ∧ (Piece d v).ncard ≤ (4 * N_row + 2) ^ d.val := by
    intro d v
    let Lv : Submodule ℤ E :=
      A ⊓ (Submodule.span ℝ (Set.range (fun j => (v j : E)))).restrictScalars ℤ
    have hLv_A : Lv ≤ A := inf_le_left
    have : DiscreteTopology Lv :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := A) (ℒ' := Lv) hLv_A
    have h1_Lv : ∀ u : Lv, u ≠ 0 → 1 ≤ ‖(u : E)‖ := by
      intro u hu0
      have huA : (⟨(u : E), hLv_A u.2⟩ : A) ≠ 0 := by
        intro h0
        apply hu0
        exact Subtype.ext (congrArg (Subtype.val : A → E) h0)
      exact hnorm1 ⟨(u : E), hLv_A u.2⟩ huA
    have hnc := HadamardCount.LatticePoints.ncard_inter_closedBall_le_of_sublattice Lv h1_Lv R_row
    have hrk_le : Module.finrank ℤ Lv ≤ d.val := by
      have h1 := Commons.Lattice.Discrete.finrank_span_eq_finrank n Lv
      have hspan_le : Submodule.span ℝ (Lv : Set E) ≤
          Submodule.span ℝ (Set.range (fun j : Fin d.val => (v j : E))) := by
        rw [Submodule.span_le]
        intro x hx
        exact hx.2
      have h2 : Module.finrank ℝ (Submodule.span ℝ (Lv : Set E)) ≤
          Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j : Fin d.val => (v j : E)))) :=
        Submodule.finrank_mono hspan_le
      have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j : Fin d.val =>
        (v j : E)))) ≤
          Fintype.card (Fin d.val) := by
        calc
          Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j : Fin d.val => (v j : E))))
              ≤ (Set.range (fun j : Fin d.val => (v j : E))).toFinset.card :=
                finrank_span_le_card _
          _ = (Finset.univ.image (fun j : Fin d.val => (v j : E))).card := by
                rw [Set.toFinset_range]
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = Fintype.card (Fin d.val) := rfl
      rw [← h1]
      exact le_trans h2 (le_trans h3 (by simp))
    refine ⟨hnc.1, le_trans hnc.2 ?_⟩
    exact Nat.pow_le_pow_right (Nat.succ_pos _) hrk_le
  have hcover : ℱ ⊆ ⋃ d : Fin b₀, ⋃ v : Fin d.val → BallA, Piece d v := by
    intro f hf
    rcases hf with ⟨hfA, hfnorm, M, hM, hfM, hrkM, hdetM⟩
    have : DiscreteTopology M :=
      Commons.Lattice.Discrete.discreteTopology_of_le (n := n) (ℒ := A) (ℒ' := M) hM
    let d : Fin b₀ := ⟨Module.finrank ℤ M, hrkM⟩
    by_cases hd0 : d.val = 0
    · have hMbot : M = ⊥ := Submission.Filtration.eq_bot_of_finrank_zero hd0
      have hf0 : f = 0 := (Submodule.mem_bot (R := ℤ)).1 (hMbot ▸ hfM)
      let v₀ : Fin d.val → BallA := fun j => False.elim (by
        have hj := j.isLt
        omega : False)
      refine Set.mem_iUnion.2 ⟨d, Set.mem_iUnion.2 ⟨v₀, ?_⟩⟩
      refine ⟨⟨hfA, ?_⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hfnorm⟩
      rw [hf0]
      exact Submodule.zero_mem _
    · have hd_pos : 0 < Module.finrank ℤ M := Nat.pos_of_ne_zero hd0
      rcases hshort M hM hd_pos hrkM hdetM with ⟨u, huM, hu_li, hu_bd⟩
      have hu_ball : ∀ j : Fin d.val, u j ∈ BallA := fun j =>
        ⟨hM (huM j), by rw [Metric.mem_closedBall, dist_zero_right]; exact hu_bd j⟩
      let v : Fin d.val → BallA := fun j => ⟨u j, hu_ball j⟩
      have hspan_eq : Submodule.span ℝ (Set.range (fun j => (v j : E))) = realSpan M := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact mem_realSpan (huM j)
        · have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = d.val := by
            rw [finrank_span_eq_card hu_li, Fintype.card_fin]
          have h2 : Module.finrank ℝ (realSpan M) = d.val :=
            Commons.Lattice.Discrete.finrank_span_eq_finrank n M
          change Module.finrank ℝ (Submodule.span ℝ (Set.range u)) =
            Module.finrank ℝ (realSpan M)
          rw [h1, h2]
      refine Set.mem_iUnion.2 ⟨d, Set.mem_iUnion.2 ⟨v, ?_⟩⟩
      refine ⟨⟨hfA, ?_⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hfnorm⟩
      change f ∈ Submodule.span ℝ (Set.range (fun j => (v j : E)))
      rw [hspan_eq]
      exact mem_realSpan hfM
  have hfin_union : (⋃ d : Fin b₀, ⋃ v : Fin d.val → BallA, Piece d v).Finite := by
    refine Set.finite_iUnion (fun d => Set.finite_iUnion (fun v => (hPiece_prop d v).1))
  have hfin_ℱ : ℱ.Finite := hfin_union.subset hcover
  refine ⟨hfin_ℱ, ?_⟩
  have hBall_bound : (BallA.ncard : ℝ) ≤ C_ball :=
    stable_ball_ncard_le A hrank hstab L
  have hC_ge_one : 1 ≤ C_ball := by
    dsimp [C_ball]
    have hexp1 : 1 ≤ Real.exp (Real.pi * σ ^ 2 * L ^ 2) :=
      Real.one_le_exp (by positivity)
    linarith
  have hncard_le : ℱ.ncard ≤ ∑ d : Fin b₀, ∑ v : Fin d.val → BallA, (Piece d v).ncard :=
    by
    calc
      ℱ.ncard ≤ (⋃ d : Fin b₀, ⋃ v : Fin d.val → BallA, Piece d v).ncard :=
          Set.ncard_le_ncard hcover hfin_union
      _ ≤ ∑ d : Fin b₀, (⋃ v : Fin d.val → BallA, Piece d v).ncard :=
          ncard_iUnion_le_sum _ (fun d => Set.finite_iUnion (fun v => (hPiece_prop d v).1))
      _ ≤ ∑ d : Fin b₀, ∑ v : Fin d.val → BallA, (Piece d v).ncard := by
          refine Finset.sum_le_sum (fun d _ => ?_)
          exact ncard_iUnion_le_sum _ (fun v => (hPiece_prop d v).1)
  have hnat_bound : (ℱ.ncard : ℝ) ≤
      ∑ d : Fin b₀, (BallA.ncard : ℝ) ^ d.val * ((4 * N_row + 2 : ℕ) : ℝ) ^ d.val := by
    have hR : (ℱ.ncard : ℝ) ≤
        ∑ d : Fin b₀, ∑ _v : Fin d.val → BallA, ((4 * N_row + 2 : ℕ) : ℝ) ^ d.val := by
      have h1 : (ℱ.ncard : ℝ) ≤
          (∑ d : Fin b₀, ∑ v : Fin d.val → BallA, (Piece d v).ncard : ℕ) := by
        exact_mod_cast hncard_le
      push_cast at h1
      refine le_trans h1 (Finset.sum_le_sum (fun d _ => Finset.sum_le_sum (fun v _ => ?_)))
      exact_mod_cast (hPiece_prop d v).2
    refine le_trans hR ?_
    refine Finset.sum_le_sum (fun d _ => ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq BallA, nsmul_eq_mul]
    push_cast
    rfl
  have hN_ge_one : (1 : ℝ) ≤ ((4 * N_row + 2 : ℕ) : ℝ) := by
    norm_cast
    omega
  calc
    (ℱ.ncard : ℝ)
        ≤ ∑ d : Fin b₀, (BallA.ncard : ℝ) ^ d.val * ((4 * N_row + 2 : ℕ) : ℝ) ^ d.val :=
          hnat_bound
    _ ≤ ∑ _d : Fin b₀, C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀ := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        have h1 : (BallA.ncard : ℝ) ^ d.val ≤ C_ball ^ b₀ := by
          calc
            (BallA.ncard : ℝ) ^ d.val ≤ C_ball ^ d.val :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hBall_bound d.val
            _ ≤ C_ball ^ b₀ := pow_le_pow_right₀ hC_ge_one d.isLt.le
        have h2 : ((4 * N_row + 2 : ℕ) : ℝ) ^ d.val ≤ ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀ :=
          pow_le_pow_right₀ hN_ge_one d.isLt.le
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (b₀ : ℝ) * C_ball ^ b₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ b₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring


/-- Let `M` be a sublattice of a weakly stable lattice. If `M` has positive rank below `b₀`
and covolume at most `exp w`, it contains `rank M` vectors that are linearly independent
over `ℝ` and have norm at most `(2 √b₀)^b₀ exp w`. -/
theorem exists_short_sublattice_vectors {n : ℕ}
    (A : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology A]
    (hstab : ∀ A' (_hA' : A' ≤ A) [DiscreteTopology A'], determinant A' ≥ 1)
    {b₀ : ℕ} {w : ℝ}
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M]
    (hM : M ≤ A) (hd_pos : 0 < Module.finrank ℤ M) (hrkM : Module.finrank ℤ M < b₀)
    (hdetM : determinant M ≤ Real.exp w) :
    ∃ u : Fin (Module.finrank ℤ M) → EuclideanSpace ℝ (Fin n),
      (∀ j, u j ∈ M) ∧ LinearIndependent ℝ u ∧
        ∀ j, ‖u j‖ ≤ (2 * Real.sqrt (b₀ : ℝ)) ^ b₀ * Real.exp w := by
  have hnorm1 : ∀ v : A, v ≠ 0 → 1 ≤ ‖(v : EuclideanSpace ℝ (Fin n))‖ :=
    Submission.LatticeBasics.norm_ge_one_of_all_subdet hstab
  have h1_M : ∀ u : M, u ≠ 0 → 1 ≤ ‖(u : EuclideanSpace ℝ (Fin n))‖ := by
    intro u hu0
    have huA : (⟨(u : EuclideanSpace ℝ (Fin n)), hM u.2⟩ : A) ≠ 0 := by
      intro h0
      apply hu0
      exact Subtype.ext (congrArg (Subtype.val : A → EuclideanSpace ℝ (Fin n)) h0)
    exact hnorm1 ⟨(u : EuclideanSpace ℝ (Fin n)), hM u.2⟩ huA
  rcases HadamardCount.LatticePoints.exists_indep_bounded_of_sublattice M hd_pos h1_M with
    ⟨u, huM, hu_li, hu_bd⟩
  refine ⟨u, huM, hu_li, fun j => le_trans (hu_bd j) ?_⟩
  have hd1 : (1 : ℝ) ≤ Real.sqrt (Module.finrank ℤ M : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd_pos)
  have hpow_le : (2 * Real.sqrt (Module.finrank ℤ M : ℝ)) ^ Module.finrank ℤ M ≤
      (2 * Real.sqrt (b₀ : ℝ)) ^ b₀ :=
    calc
      (2 * Real.sqrt (Module.finrank ℤ M : ℝ)) ^ Module.finrank ℤ M
          ≤ (2 * Real.sqrt (Module.finrank ℤ M : ℝ)) ^ b₀ :=
            pow_le_pow_right₀ (by linarith) hrkM.le
      _ ≤ (2 * Real.sqrt (b₀ : ℝ)) ^ b₀ :=
            pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (by exact_mod_cast hrkM.le)) (by norm_num)) b₀
  exact mul_le_mul hpow_le hdetM (Submission.Uncrossing.det_pos (L := M)).le (by positivity)

end StableBallCount

end HadamardCount.SingleScale
