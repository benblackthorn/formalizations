/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md.
   Public imports through removed empty modules were expanded here. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Order.CompletePartialOrder
public import Submission.Commons.Geometry.Convex.convexHull_eq_image_simplex
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-
# Lemmas for John's ellipsoid argument

The file gives identities for the Frobenius pairing, compactness of convex hulls,
and bounds for small perturbations of an inscribed Euclidean ball.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Set Metric Filter
open scoped Topology RealInnerProductSpace Pointwise

namespace Commons.Geometry.Convex.John

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]




/-! ### The Frobenius pairing on endomorphisms

Fix an orthonormal basis `e` of `V`. The Frobenius pairing is
`frob e A B = ∑ i, ⟪A (e i), B (e i)⟫`. Its pairing with `rankOne u` gives
the quadratic form `u ↦ ⟪A u, u⟫`. -/

section Frobenius

variable {ι : Type*} [Fintype ι]

/-- The operator `x ↦ ⟪x, u⟫ • u` has rank one for `u ≠ 0` and is zero for `u = 0`. -/
def rankOne (u : V) : V →L[ℝ] V :=
  ContinuousLinearMap.smulRight ((InnerProductSpace.toDual ℝ V) u) u

lemma rankOne_apply (u x : V) : rankOne u x = inner ℝ u x • u := by
  rw [rankOne, ContinuousLinearMap.smulRight_apply]
  congr 1

omit [FiniteDimensional ℝ V] in
lemma sum_repr_inner (e : OrthonormalBasis ι ℝ V) (x : V) :
    x = ∑ i, inner ℝ (e i) x • e i := by
  conv_lhs => rw [← OrthonormalBasis.sum_repr e x]
  exact Finset.sum_congr rfl fun i _ => by rw [OrthonormalBasis.repr_apply_apply]

omit [FiniteDimensional ℝ V] in
lemma map_sum_repr (e : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] V) (x : V) :
    A x = ∑ i, inner ℝ (e i) x • A (e i) := by
  conv_lhs => rw [sum_repr_inner e x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]

/-- The Frobenius pairing of endomorphisms, relative to a fixed orthonormal basis. -/
def frob (e : OrthonormalBasis ι ℝ V) (A B : V →L[ℝ] V) : ℝ :=
  ∑ i, inner ℝ (A (e i)) (B (e i))

omit [FiniteDimensional ℝ V] in
lemma frob_comm (e : OrthonormalBasis ι ℝ V) (A B : V →L[ℝ] V) : frob e A B = frob e B A := by
  simp only [frob]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

omit [FiniteDimensional ℝ V] in
lemma frob_add_left (e : OrthonormalBasis ι ℝ V) (A A' B : V →L[ℝ] V) :
    frob e (A + A') B = frob e A B + frob e A' B := by
  simp only [frob, add_apply, inner_add_left, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ V] in
lemma frob_add_right (e : OrthonormalBasis ι ℝ V) (A B B' : V →L[ℝ] V) :
    frob e A (B + B') = frob e A B + frob e A B' := by
  rw [frob_comm, frob_add_left, frob_comm e B A, frob_comm e B' A]

omit [FiniteDimensional ℝ V] in
lemma frob_smul_left (e : OrthonormalBasis ι ℝ V) (c : ℝ) (A B : V →L[ℝ] V) :
    frob e (c • A) B = c * frob e A B := by
  simp only [frob, smul_apply, inner_smul_left, RCLike.conj_to_real, Finset.mul_sum]

omit [FiniteDimensional ℝ V] in
lemma frob_smul_right (e : OrthonormalBasis ι ℝ V) (c : ℝ) (A B : V →L[ℝ] V) :
    frob e A (c • B) = c * frob e A B := by
  rw [frob_comm, frob_smul_left, frob_comm e B A]

omit [FiniteDimensional ℝ V] in
lemma frob_self_nonneg (e : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] V) : 0 ≤ frob e A A := by
  simp only [frob]
  exact Finset.sum_nonneg fun i _ => real_inner_self_nonneg

omit [FiniteDimensional ℝ V] in
lemma frob_self_eq_zero (e : OrthonormalBasis ι ℝ V) {A : V →L[ℝ] V} (h : frob e A A = 0) :
    A = 0 := by
  simp only [frob] at h
  have h2 : ∀ i, A (e i) = 0 := by
    intro i
    have h1 : inner ℝ (A (e i)) (A (e i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => real_inner_self_nonneg)).mp h i
        (Finset.mem_univ i)
    simpa using h1
  ext x
  rw [map_sum_repr e A x]
  simp [h2]

/-- The key identity: the Frobenius pairing with a rank-one operator is the corresponding
quadratic form. -/
lemma frob_rankOne (e : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] V) (u : V) :
    frob e A (rankOne u) = inner ℝ (A u) u := by
  simp only [frob, rankOne_apply, inner_smul_right]
  rw [map_sum_repr e A u, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (e i) u]










/-- The rank-one operator depends continuously on its argument. -/
lemma continuous_rankOne [CompleteSpace V] :
    Continuous fun u : V => (rankOne u : V →L[ℝ] V) := by
  have h1 : Continuous fun u : V =>
      (ContinuousLinearMap.smulRightL ℝ V V (InnerProductSpace.toDual ℝ V u)) :=
    (ContinuousLinearMap.smulRightL ℝ V V).continuous.comp (InnerProductSpace.toDual ℝ V).continuous
  have h2 : Continuous fun u : V =>
      ContinuousLinearMap.smulRightL ℝ V V (InnerProductSpace.toDual ℝ V u) u :=
    h1.clm_apply continuous_id
  simpa [rankOne, ContinuousLinearMap.smulRightL_apply_apply] using h2

omit [FiniteDimensional ℝ V] in
lemma frob_neg_left (e : OrthonormalBasis ι ℝ V) (A B : V →L[ℝ] V) :
    frob e (-A) B = -frob e A B := by
  rw [show -A = (-1 : ℝ) • A by rw [neg_one_smul], frob_smul_left]
  ring

omit [FiniteDimensional ℝ V] in
lemma frob_neg_right (e : OrthonormalBasis ι ℝ V) (A B : V →L[ℝ] V) :
    frob e A (-B) = -frob e A B := by
  rw [frob_comm e A (-B), frob_neg_left, frob_comm e B A]

omit [FiniteDimensional ℝ V] in
lemma frob_sub_right (e : OrthonormalBasis ι ℝ V) (A B C : V →L[ℝ] V) :
    frob e A (B - C) = frob e A B - frob e A C := by
  rw [sub_eq_add_neg, show -C = (-1 : ℝ) • C by rw [neg_one_smul], frob_add_right, frob_smul_right]
  ring



end Frobenius

/-! ### Compactness of the convex hull of a compact set -/

section HullCompact

/-- The convex hull of a compact set in a finite-dimensional real normed space is compact. -/
theorem isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  set n := Module.finrank ℝ E
  set m := n + 1 with hm
  have hcont : Continuous fun q : (Fin m → E) × (Fin m → ℝ) => ∑ i, q.2 i • q.1 i := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((continuous_apply i).comp continuous_snd).smul
      ((continuous_apply i).comp continuous_fst))
  set S : Set ((Fin m → E) × (Fin m → ℝ)) :=
    {q | (∀ i, q.1 i ∈ s) ∧ (∀ i, 0 ≤ q.2 i) ∧ (∑ i, q.2 i) = 1} with hS
  have hsimplex : IsCompact {t : Fin m → ℝ | (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1} := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ =>
      (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1))) ?_ ?_
    · rw [show {t : Fin m → ℝ | (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1}
          = {t | ∀ i, 0 ≤ t i} ∩ {t | (∑ i, t i) = 1} by ext t; simp]
      refine IsClosed.inter ?_ ?_
      · rw [show {t : Fin m → ℝ | ∀ i, 0 ≤ t i} = ⋂ i, {t | (0:ℝ) ≤ t i} by ext t; simp]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    · intro t ht
      simp only [Set.mem_univ_pi, Set.mem_Icc]
      intro i
      refine ⟨ht.1 i, ?_⟩
      have h := Finset.single_le_sum (f := t) (fun j _ => ht.1 j) (Finset.mem_univ i)
      linarith [h, ht.2]
  have hScompact : IsCompact S := by
    rw [hS]
    refine IsCompact.of_isClosed_subset
      ((isCompact_univ_pi fun _ => hs).prod hsimplex) ?_ ?_
    · rw [show {q : (Fin m → E) × (Fin m → ℝ) |
          (∀ i, q.1 i ∈ s) ∧ (∀ i, 0 ≤ q.2 i) ∧ (∑ i, q.2 i) = 1}
          = {q | ∀ i, q.1 i ∈ s} ∩ ({q | ∀ i, 0 ≤ q.2 i} ∩ {q | (∑ i, q.2 i) = 1}) by
        ext q; simp]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
      · rw [show {q : (Fin m → E) × (Fin m → ℝ) | ∀ i, q.1 i ∈ s} = ⋂ i, {q | q.1 i ∈ s} by
          ext q; simp]
        exact isClosed_iInter fun i => hs.isClosed.preimage ((continuous_apply i).comp continuous_fst)
      · rw [show {q : (Fin m → E) × (Fin m → ℝ) | ∀ i, 0 ≤ q.2 i} = ⋂ i, {q | (0:ℝ) ≤ q.2 i} by
          ext q; simp]
        exact isClosed_iInter fun i =>
          isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
      · exact isClosed_eq (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).comp continuous_snd) continuous_const
    · intro q hq
      simp only [Set.mem_prod, Set.mem_univ_pi]
      exact ⟨hq.1, hq.2.1, hq.2.2⟩
  have hSimage : (fun q : (Fin m → E) × (Fin m → ℝ) => ∑ i, q.2 i • q.1 i) '' S
      = convexHull ℝ s := by
    rw [hS]
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨q, hq, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hq.2.1 i) (by simpa using hq.2.2)
        (fun i _ => subset_convexHull ℝ s (hq.1 i))
    · intro x hx
      obtain ⟨ι, hι, z, w, hzs, hind, hwpos, hwsum, hwz⟩ :=
        eq_pos_convex_span_of_mem_convexHull (𝕜 := ℝ) hx
      obtain ⟨p, hp⟩ := (convexHull_nonempty_iff (𝕜 := ℝ) (s := s)).mp ⟨x, hx⟩
      have hcard : Fintype.card ι ≤ m := by
        rw [hm]
        have h1 := hind.card_le_finrank_succ
        have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E :=
          Submodule.finrank_le _
        exact le_trans h1 (Nat.add_le_add_right h2 1)
      obtain ⟨y, t, hy, ht0, htsum, hyt⟩ :=
        exists_fin_sum_of_card_le hcard z w (fun i => (hwpos i).le) hwsum p
      refine ⟨(y, t), ⟨?_, ht0, htsum⟩, ?_⟩
      · intro i
        rcases hy i with h | h
        · exact hzs h
        · rw [Set.mem_singleton_iff] at h
          show y i ∈ s
          rw [h]; exact hp
      · simp only [hyt, hwz]
  rw [← hSimage]
  exact hScompact.image hcont

end HullCompact

/-! ### The perturbation step -/

section Perturbation

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
/-- The set of contact points `∂K ∩ S^{n-1}` of a compact set is compact. -/
lemma isCompact_frontier_inter_sphere {K : Set V} (hcomp : IsCompact K) :
    IsCompact (frontier K ∩ Metric.sphere (0 : V) 1) := by
  refine IsCompact.of_isClosed_subset hcomp (isClosed_frontier.inter isClosed_sphere) ?_
  rintro u ⟨hu, -⟩
  exact hcomp.isClosed.closure_eq ▸ frontier_subset_closure hu

/-- Let `K` be compact and contain the closed unit ball. Assume `⟨K₀ u, u⟩ + ⟨b, u⟩ < 0`
for every `u ∈ frontier K` with `‖u‖ = 1`. Then for all sufficiently small `t > 0`, the
image of the closed unit ball under `y ↦ t • b + (1 + t • K₀) y` lies in `K`. -/
theorem john_perturbation_membership {K : Set V} (hcomp : IsCompact K)
    (hB : closedBall (0 : V) 1 ⊆ K) {K₀ : V →L[ℝ] V} {b : V}
    (hneg : ∀ u ∈ frontier K, ‖u‖ = 1 → inner ℝ (K₀ u) u + inner ℝ b u < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ∈ Set.Ioo 0 δ → ∀ y : V, ‖y‖ ≤ 1 →
      t • b + (1 + t • K₀) y ∈ K := by
  classical
  have hsphere : ∀ u : V, (u ∈ Metric.sphere (0 : V) 1 ↔ ‖u‖ = 1) := by
    intro u
    rw [mem_sphere, dist_eq_norm, sub_zero]
  have hball_int : ball (0 : V) 1 ⊆ interior K :=
    interior_maximal (ball_subset_closedBall.trans hB) isOpen_ball
  set ψ : V → ℝ := fun y => inner ℝ (K₀ y) y + inner ℝ b y with hψdef
  have hψcont : Continuous ψ := by
    rw [hψdef]
    exact (K₀.continuous.inner continuous_id).add (continuous_const.inner continuous_id)
  -- (1) a strict uniform bound for `ψ` on the contact set
  obtain ⟨c, hc, hψle⟩ : ∃ c : ℝ, c < 0 ∧
      ∀ u ∈ frontier K, ‖u‖ = 1 → ψ u ≤ c := by
    rcases Set.eq_empty_or_nonempty (frontier K ∩ Metric.sphere (0 : V) 1) with hemp | ⟨u₀, hu₀⟩
    · refine ⟨-1, by norm_num, fun u hu h1 => ?_⟩
      have hmem : u ∈ frontier K ∩ Metric.sphere (0 : V) 1 := ⟨hu, (hsphere u).mpr h1⟩
      rw [hemp] at hmem
      exact absurd hmem (by simp)
    · obtain ⟨u₁, hu₁, hmax⟩ := (isCompact_frontier_inter_sphere hcomp).exists_isMaxOn
        ⟨u₀, hu₀⟩ hψcont.continuousOn
      refine ⟨ψ u₁, hneg u₁ hu₁.1 ((hsphere u₁).mp hu₁.2), fun u hu h1 => ?_⟩
      exact hmax ⟨hu, (hsphere u).mpr h1⟩
  -- (2) a uniform bound for `b + K₀ y` on the unit ball
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : V, ‖y‖ ≤ 1 → ‖b + K₀ y‖ ≤ C := by
    obtain ⟨y₀, -, hmax⟩ := (isCompact_closedBall (0 : V) 1).exists_isMaxOn
      ⟨0, by simp⟩ ((continuous_const.add K₀.continuous).norm.continuousOn)
    exact ⟨‖b + K₀ y₀‖, norm_nonneg _, fun y hy =>
      hmax (by rwa [mem_closedBall, dist_zero_right])⟩
  -- (3) the tube around the contact set
  set W : Set V := {y | ψ y < c / 2 ∧ ‖b + K₀ y‖ < C + 1} with hWdef
  have hWopen : IsOpen W := by
    rw [hWdef]
    exact (isOpen_lt hψcont continuous_const).inter
      (isOpen_lt (continuous_const.add K₀.continuous).norm continuous_const)
  have hUsubW : frontier K ∩ Metric.sphere (0 : V) 1 ⊆ W := by
    rintro u ⟨hu, h1⟩
    have h1' : ‖u‖ = 1 := (hsphere u).mp h1
    exact ⟨lt_of_le_of_lt (hψle u hu h1') (by linarith),
      lt_of_le_of_lt (hC u (by rw [h1'])) (by linarith)⟩
  have hdiff : closedBall (0 : V) 1 \ W ⊆ interior K := by
    rintro y ⟨hy, hyW⟩
    by_contra hyint
    have hyK : y ∈ K := hB hy
    have hyfront : y ∈ frontier K := (mem_frontier_iff_notMem_interior hyK).mpr hyint
    have hnorm : ‖y‖ = 1 := by
      by_contra hne
      have hlt : ‖y‖ < 1 := lt_of_le_of_ne (by rwa [mem_closedBall, dist_zero_right] at hy) hne
      exact hyint (hball_int (by rwa [mem_ball, dist_zero_right]))
    exact hyW (hUsubW ⟨hyfront, (hsphere y).mpr hnorm⟩)
  obtain ⟨η, hη, hηK⟩ := ((isCompact_closedBall (0 : V) 1).diff hWopen).exists_cthickening_subset_open
    isOpen_interior hdiff
  -- (4) the conclusion
  have hCpos : (0 : ℝ) < C + 1 := by linarith
  have hC1 : (0 : ℝ) < (C + 1) ^ 2 := by positivity
  have hη1 : (0 : ℝ) < η / (C + 1) := div_pos hη hCpos
  have hpos1 : (0 : ℝ) < -c / (C + 1) ^ 2 := div_pos (by linarith) hC1
  refine ⟨min ((-c) / (C + 1) ^ 2) (η / (C + 1)), lt_min hpos1 hη1, ?_⟩
  rintro t ⟨ht0, htlt⟩ y hy
  have hmem_ball : ∀ x : V, ‖x‖ < 1 → x ∈ K := fun x hx =>
    hB (ball_subset_closedBall (by rwa [mem_ball, dist_zero_right]))
  have hsplit : t • b + (1 + t • K₀) y = y + t • (b + K₀ y) := by
    rw [add_apply, one_apply_eq_self, smul_apply]
    module
  by_cases hyW : y ∈ W
  · -- inside the tube: the perturbed point stays in the open unit ball
    obtain ⟨hψy, hwy⟩ := hyW
    have hlt : t * (C + 1) ^ 2 < -c :=
      (lt_div_iff₀ hC1).mp (lt_of_lt_of_le htlt (min_le_left _ _))
    refine hmem_ball _ ?_
    rw [hsplit]
    have h3 : inner ℝ y (t • (b + K₀ y)) = t * ψ y := by
      rw [inner_smul_right, inner_add_right, ← real_inner_comm y b, ← real_inner_comm y (K₀ y),
        hψdef]
      ring
    have h4 : ‖t • (b + K₀ y)‖ = t * ‖b + K₀ y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y, hy]
    have hkey : ‖y + t • (b + K₀ y)‖ ^ 2 < 1 := by
      rw [norm_add_sq_real, h3, h4]
      have hA : 2 * t * ψ y < t * c := by nlinarith [hψy, ht0]
      have hB1 : 0 ≤ t * ‖b + K₀ y‖ := mul_nonneg ht0.le (norm_nonneg _)
      have hB2 : (t * ‖b + K₀ y‖) ^ 2 < t ^ 2 * (C + 1) ^ 2 := by
        have h1 : (t * (C + 1)) ^ 2 = t ^ 2 * (C + 1) ^ 2 := by ring
        rw [← h1]
        exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hwy ht0) hB1 (by norm_num)
      have hC2 : t ^ 2 * (C + 1) ^ 2 < -t * c := by nlinarith [hlt, ht0]
      nlinarith [hy2, hA, hB2, hC2]
    nlinarith [norm_nonneg (y + t • (b + K₀ y)), hkey]
  · -- outside the tube: within a uniform thickening of the unit ball
    have hlt : t * (C + 1) < η :=
      (lt_div_iff₀ hCpos).mp
        (lt_of_lt_of_le htlt (min_le_right _ _))
    have hmem : y ∈ closedBall (0 : V) 1 \ W :=
      ⟨by rwa [mem_closedBall, dist_zero_right], hyW⟩
    have hdist : dist (t • b + (1 + t • K₀) y) y ≤ η := by
      rw [dist_eq_norm, show t • b + (1 + t • K₀) y - y = t • (b + K₀ y) by
        rw [add_apply, one_apply_eq_self, smul_apply]
        module, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      calc t * ‖b + K₀ y‖ ≤ t * C := mul_le_mul_of_nonneg_left (hC y hy) ht0.le
        _ ≤ t * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ ≤ η := hlt.le
    exact interior_subset (hηK (Metric.mem_cthickening_of_dist_le _ _ η _ hmem hdist))

end Perturbation

/-! ### The determinant of a small perturbation of the identity -/

section DetPerturbation

open Polynomial in
/-- For a linear map `A` of positive trace, the determinant of `1 + t • A` exceeds `1` in absolute
value for all sufficiently small positive `t`. -/
theorem det_one_add_smul_gt_one (A : V →L[ℝ] V)
    (h : 0 < LinearMap.trace ℝ V A.toLinearMap) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ∈ Set.Ioo 0 δ → 1 < |(1 + t • A).det| := by
  classical
  let b := (stdOrthonormalBasis ℝ V).toBasis
  let M : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    LinearMap.toMatrix b b A.toLinearMap
  let q : Polynomial ℝ := (Matrix.det (1 + (X : ℝ[X]) • M.map Polynomial.C)).divX.divX
  have htrace : M.trace = LinearMap.trace ℝ V A.toLinearMap :=
    (LinearMap.trace_eq_matrix_trace ℝ b A.toLinearMap).symm
  have hdet : ∀ t : ℝ, (1 + t • A).det
      = 1 + (LinearMap.trace ℝ V A.toLinearMap) * t + q.eval t * t ^ 2 := by
    intro t
    have h1 : ((1 + t • A : V →L[ℝ] V) : V →ₗ[ℝ] V) = 1 + t • A.toLinearMap := by
      rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.toLinearMap_one]
    have h2 : LinearMap.toMatrix b b ((1 + t • A : V →L[ℝ] V) : V →ₗ[ℝ] V) = 1 + t • M := by
      rw [h1, LinearEquiv.map_add, LinearEquiv.map_smul, LinearMap.toMatrix_one]

    have h3 : (1 + t • A : V →L[ℝ] V).det
        = (1 + t • M).det := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, h2]
    rw [h3, Matrix.det_one_add_smul, htrace]
  obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) (q.continuous.abs.continuousOn)
  set K : ℝ := |q.eval t₀|
  have hK0 : 0 ≤ K := abs_nonneg _
  have hKq : ∀ t ∈ Set.Icc (0 : ℝ) 1, |q.eval t| ≤ K := fun t ht => hmax ht
  refine ⟨min 1 (LinearMap.trace ℝ V A.toLinearMap / (K + 1)),
    lt_min zero_lt_one (div_pos h (by linarith)), ?_⟩
  intro t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have htt : t * (K + 1) < LinearMap.trace ℝ V A.toLinearMap :=
    (lt_div_iff₀ (by linarith : (0 : ℝ) < K + 1)).mp (lt_of_lt_of_le ht.2 (min_le_right _ _))
  have hqt := hKq t ⟨ht0.le, ht1.le⟩
  have hpos : 0 < LinearMap.trace ℝ V A.toLinearMap + t * q.eval t := by
    have h1 : -K ≤ q.eval t := by linarith [abs_le.mp hqt]
    nlinarith [h1, htt, ht0]
  have hgt : 1 < (1 + t • A).det := by
    rw [hdet t]
    nlinarith [hpos, ht0]
  rwa [abs_of_pos (by linarith)]

end DetPerturbation



/-! ### The Frobenius pairing with the identity -/

section Crux

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ V] in
/-- The Frobenius pairing of the identity with an endomorphism. -/
lemma frob_one (e : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] V) :
    frob e (1 : V →L[ℝ] V) A = ∑ i, inner ℝ (e i) (A (e i)) := by
  simp only [frob, one_apply_eq_self]

end Crux

end Commons.Geometry.Convex.John
