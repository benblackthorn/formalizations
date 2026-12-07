-- Modified for the Hadamard counting supplement. Reuse translation and restricted-volume identities for Voronoi pieces.
-- Remove `DiscreteTopology ℒ` from `psiCan`, `psiCan_eq_self`, and `strict_of_interior_voronoi`.
-- The local translation lemma `psiCan_eq_translate_of_mem_openCell` uses discreteness.
-- Modified for the Hadamard counting supplement. Use `simp` in place of `simpa`
-- in `psi_eq_of_voronoi_interior`.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

-- Modified for the Hadamard counting supplement. Remove the full-rank witness `IsZLattice ℝ ℒ`
-- from the closest-vector map, its specification and translation lemmas, and the Voronoi-piece
-- covering, disjointness and integral lemmas that use them.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Voronoi
public import Submission.VoronoiMeasure

@[expose] public section

open Module MeasureTheory Metric Set
open scoped Real BigOperators InnerProductSpace RealInnerProductSpace ENNReal NNReal Pointwise
set_option autoImplicit false

/-! # Closest lattice points and Voronoi pieces

Subtracting a closest lattice point from `x` gives a point in the Voronoi cell
with norm at most `‖x‖`. This map is injective on the interior of a set whose nonzero
lattice translates are disjoint from that interior.

On each open Voronoi cell, the closest point is unique and the map is a translation.
The intersections with those cells partition the interior up to a null set for a
discrete lattice. These pieces give a decomposition of the interior integral and
a change of variables under the cell translations. -/

namespace Submission.Cvp

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "VC" => Submission.Voronoi.voronoi

/-- A closest lattice point to `x` (arbitrary tie-breaking). -/
noncomputable def cvp {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (x : E) : ℒ :=
  Classical.choose (Submission.VoronoiMeasure.exists_nearest_lattice_point (ℒ := ℒ) x)

/-- `cvp (ℒ := ℒ) x` is indeed closest to `x` among all lattice points. -/
lemma cvp_spec {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (x : E) :
    ∀ z : ℒ, ‖x - (z : E)‖ ≥ ‖x - ((cvp (ℒ := ℒ) x : ℒ) : E)‖ :=
  Classical.choose_spec (Submission.VoronoiMeasure.exists_nearest_lattice_point (ℒ := ℒ) x)

/-- The closest-vector map `ψ(x) := x − cvp(x)`. -/
noncomputable def psi {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (x : E) : E :=
  x - ((cvp (ℒ := ℒ) x : ℒ) : E)


/-- The distance from `x` to its closest lattice point is `‖ψ(x)‖`. -/
lemma dist_cvp_eq {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (x : E) : ‖x - ((cvp (ℒ := ℒ) x : ℒ) : E)‖ = ‖psi (ℒ := ℒ) x‖ := by
  rfl

/-- `ψ` shrinks the norm: `‖ψ(x)‖ ≤ ‖x‖` (because `0 ∈ ℒ`). -/
lemma norm_psi_le {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (x : E) : ‖psi (ℒ := ℒ) x‖ ≤ ‖x‖ := by
  have h0 := cvp_spec (ℒ := ℒ) x 0
  rw [dist_cvp_eq] at h0
  simpa using h0

/-- If `ψ(x) = ψ(x')` then `x − x'` is the difference of the two closest lattice
points (hence a lattice point). -/
lemma cvp_diff_of_psi_eq {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (x x' : E) :
    psi (ℒ := ℒ) x = psi (ℒ := ℒ) x' →
      x - x' = ((cvp (ℒ := ℒ) x : ℒ) : E) - ((cvp (ℒ := ℒ) x' : ℒ) : E) := by
  intro h
  have h' : x - ((cvp (ℒ := ℒ) x : ℒ) : E) = x' - ((cvp (ℒ := ℒ) x' : ℒ) : E) := by
    simpa [psi] using h
  calc
    x - x' = (x - ((cvp (ℒ := ℒ) x : ℒ) : E)) - (x' - ((cvp (ℒ := ℒ) x' : ℒ) : E))
        + (((cvp (ℒ := ℒ) x : ℒ) : E) - ((cvp (ℒ := ℒ) x' : ℒ) : E)) := by abel
    _ = 0 + (((cvp (ℒ := ℒ) x : ℒ) : E) - ((cvp (ℒ := ℒ) x' : ℒ) : E)) := by
      rw [h']
      abel
    _ = ((cvp (ℒ := ℒ) x : ℒ) : E) - ((cvp (ℒ := ℒ) x' : ℒ) : E) := by abel

/-- `ψ` is injective on the interior of any set whose distinct translates do not
overlap its interior (the "fundamental body" disjointness). -/
lemma psi_injective_on_interior {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (K : Set E)
    (hK : ∀ y : ℒ, y ≠ 0 → Disjoint (interior K) (((y : E) +ᵥ K))) :
    Set.InjOn (psi (ℒ := ℒ)) (interior K) := by
  intro x hx x' hx' hpsi
  have hy_eq : x - x' = ((cvp (ℒ := ℒ) x : ℒ) : E) - ((cvp (ℒ := ℒ) x' : ℒ) : E) :=
    cvp_diff_of_psi_eq (ℒ := ℒ) x x' hpsi
  let y : ℒ := cvp (ℒ := ℒ) x - cvp (ℒ := ℒ) x'
  have hy : (y : E) = x - x' := by
    dsimp [y]
    exact hy_eq.symm
  by_cases hy0 : y = 0
  · have hy0' : cvp (ℒ := ℒ) x - cvp (ℒ := ℒ) x' = 0 := by
      change y = 0
      exact hy0
    have hcvpeq : cvp (ℒ := ℒ) x = cvp (ℒ := ℒ) x' := sub_eq_zero.mp hy0'
    have hceq : ((cvp (ℒ := ℒ) x : ℒ) : E) = ((cvp (ℒ := ℒ) x' : ℒ) : E) := by rw [hcvpeq]
    have hxx' : x - x' = 0 := by rw [hy_eq, hceq, sub_self]
    exact sub_eq_zero.mp hxx'
  · have hxmem : x ∈ ((y : E) +ᵥ K) := by
      rw [Set.mem_vadd_set]
      use x', interior_subset hx'
      change (y : E) + x' = x
      rw [hy]
      abel
    exfalso
    exact (hK y hy0).ne_of_mem hx hxmem rfl





/-- Lattice points in a closed ball form a finite set. -/
lemma finite_lattice_points_in_ball {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (c : E) (R : ℝ) :
    {y : ℒ | ‖(y : E) - c‖ ≤ R}.Finite := by
  classical
  have hclosed : IsClosed (ℒ.toAddSubgroup : Set E) :=
    AddSubgroup.isClosed_of_discreteTopology (G := E) (U := ℒ.toAddSubgroup)
  have hdisc : IsDiscrete (ℒ.toAddSubgroup : Set E) := DiscreteTopology.isDiscrete
  have himg : (fun y : ℒ => (y : E)) '' {y : ℒ | ‖(y : E) - c‖ ≤ R} ⊆
      Metric.closedBall c R ∩ (ℒ.toAddSubgroup : Set E) := by
    rintro v ⟨y, hy, rfl⟩
    refine ⟨?_, (Submodule.mem_toAddSubgroup (p := ℒ)).mpr y.2⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy
  have hinj : Set.InjOn (fun y : ℒ => (y : E)) {y : ℒ | ‖(y : E) - c‖ ≤ R} :=
    (Subtype.coe_injective).injOn
  exact ((Metric.finite_isBounded_inter_isClosed hdisc Metric.isBounded_closedBall hclosed).subset himg).of_finite_image hinj

/-- An interior point of the Voronoi cell strictly satisfies every constraint
indexed by a nonzero lattice point. -/
lemma strict_of_interior_voronoi {ℒ : Submodule ℤ E}
    {x : E} (hx : x ∈ interior (VC ℒ)) :
    ∀ y : ℒ, y ≠ 0 → ⟪x, (y : E)⟫_ℝ < ‖(y : E)‖ ^ 2 / 2 := by
  intro y hy0
  have hmem := (Submission.Voronoi.mem_voronoi.mp (interior_subset hx)) y
  have hle : ⟪x, (y : E)⟫_ℝ ≤ ‖(y : E)‖ ^ 2 / 2 := hmem
  have hne0 : ‖(y : E)‖ ≠ 0 := by
    intro hn
    exact hy0 (Subtype.ext (norm_eq_zero.mp hn))
  by_contra hlt
  have heq : ⟪x, (y : E)⟫_ℝ = ‖(y : E)‖ ^ 2 / 2 := le_antisymm hle (le_of_not_gt hlt)
  rcases (Metric.isOpen_iff.mp isOpen_interior) x hx with ⟨r, hr, hball⟩
  let δ : ℝ := r / (2 * ‖(y : E)‖)
  have hypos : 0 < ‖(y : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact div_pos hr (mul_pos two_pos hypos)
  have hδy : ‖δ • (y : E)‖ < r := by
    rw [norm_smul]
    rw [Real.norm_eq_abs, abs_of_pos hδpos]
    dsimp [δ]
    calc
      (r / (2 * ‖(y : E)‖)) * ‖(y : E)‖ = r / 2 := by
        field_simp [hne0]
      _ < r := by linarith [hr]
  have hballmem : x + δ • (y : E) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, smul_eq_mul] using hδy
  have hviol : ‖(y : E)‖ ^ 2 / 2 < ⟪x + δ • (y : E), (y : E)⟫_ℝ := by
    have hinner : ⟪δ • (y : E), (y : E)⟫_ℝ = δ * ‖(y : E)‖ ^ 2 := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hδpos2 : 0 < δ * ‖(y : E)‖ ^ 2 := mul_pos hδpos (sq_pos_of_ne_zero hne0)
    rw [inner_add_left, hinner]
    nlinarith [heq, hδpos2]
  have hvc := hball hballmem
  exact (not_le_of_gt hviol) ((Submission.Voronoi.mem_voronoi.mp (interior_subset hvc)) y)

/-- If `x` strictly satisfies every constraint indexed by a nonzero lattice point,
then `x` is in the interior of the Voronoi cell.

Let `R = 2‖x‖ + 1`. For nonzero lattice points of norm at most `R`, use the
minimum of the positive normalized slacks when this finite set is nonempty.
If it is empty, use radius `1/4`. For points of norm greater than `R`,
Cauchy–Schwarz gives a slack of at least `‖y‖/2`. These bounds give a ball
around `x` in the Voronoi cell. -/
lemma interior_voronoi_of_strict {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (x : E)
    (h : ∀ y : ℒ, y ≠ 0 → ⟪x, (y : E)⟫_ℝ < ‖(y : E)‖ ^ 2 / 2) :
    x ∈ interior (VC ℒ) := by
  classical
  let R : ℝ := 2 * ‖x‖ + 1
  -- finite set of lattice points within the ball of radius R
  have hFin : {y : ℒ | y ≠ 0 ∧ ‖(y : E)‖ ≤ R}.Finite := by
    refine (finite_lattice_points_in_ball (ℒ := ℒ) (0 : E) R).subset ?_
    rintro y ⟨_hy0, hyR⟩
    simpa using hyR
  let F : Finset ℒ := hFin.toFinset
  have hFmem : ∀ y : ℒ, y ∈ F ↔ y ≠ 0 ∧ ‖(y : E)‖ ≤ R := by
    intro y
    exact hFin.mem_toFinset
  -- slack δ_y and normalized slack f_y on nonzero lattice points
  let δ : ℒ → ℝ := fun y => ‖(y : E)‖ ^ 2 / 2 - ⟪x, (y : E)⟫_ℝ
  let f : ℒ → ℝ := fun y => δ y / ‖(y : E)‖
  have hδpos (y : ℒ) (hy0 : y ≠ 0) : 0 < δ y := by
    dsimp [δ]
    linarith [h y hy0]
  have hfpos (y : ℒ) (hyF : y ∈ F) : 0 < f y := by
    have hyS := (hFmem y).mp hyF
    have hypos : 0 < ‖(y : E)‖ := by
      have hne : ‖(y : E)‖ ≠ 0 := by
        intro hn
        exact hyS.1 (Subtype.ext (norm_eq_zero.mp hn))
      exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    dsimp [f, δ]
    exact div_pos (hδpos y hyS.1) hypos
  -- tail estimate: for ‖y‖ ≥ R the slack covers ε·‖y‖ for any ε ≤ 1/2
  have htail (ε : ℝ) (hε : ε ≤ (1 : ℝ) / 2) (y : ℒ)
      (hybig : R < ‖(y : E)‖) :
      ε * ‖(y : E)‖ ≤ ‖(y : E)‖ ^ 2 / 2 - ⟪x, (y : E)⟫_ℝ := by
    have hy0' : 0 ≤ ‖(y : E)‖ := norm_nonneg _
    have hcs : ⟪x, (y : E)⟫_ℝ ≤ ‖x‖ * ‖(y : E)‖ := real_inner_le_norm x (y : E)
    have hlin : 2 * ‖x‖ + 1 ≤ ‖(y : E)‖ := by
      dsimp [R] at hybig
      exact le_of_lt hybig
    have hsq : (2 * ‖x‖ + 1) * ‖(y : E)‖ ≤ ‖(y : E)‖ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hlin hy0'
    have hhalf : (1 : ℝ) / 2 * ‖(y : E)‖ ≤ ‖(y : E)‖ ^ 2 / 2 - ⟪x, (y : E)⟫_ℝ := by
      nlinarith [hcs, hsq, hy0']
    have hεy : ε * ‖(y : E)‖ ≤ (1 : ℝ) / 2 * ‖(y : E)‖ :=
      mul_le_mul_of_nonneg_right hε hy0'
    linarith
  have interior_of_slack (ε : ℝ) (hε : 0 < ε)
      (hslack : ∀ y : ℒ, y ≠ 0 → ε * ‖(y : E)‖ ≤ δ y) :
      x ∈ interior (VC ℒ) := by
    have hball : Metric.ball x ε ⊆ VC ℒ := by
      intro z hz
      rw [Submission.Voronoi.mem_voronoi]
      intro y
      by_cases hy : y = 0
      · subst y
        simp
      · have hzle : ‖z - x‖ ≤ ε := by
          simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).le
        have hcs := real_inner_le_norm (z - x) (y : E)
        have hm := mul_le_mul_of_nonneg_right hzle (norm_nonneg (y : E))
        have hdy := hslack y hy
        dsimp [δ] at hdy
        have hz' : z = x + (z - x) := by abel
        calc
          ⟪z, (y : E)⟫_ℝ = ⟪x, (y : E)⟫_ℝ + ⟪z - x, (y : E)⟫_ℝ := by
            rw [← inner_add_left, ← hz']
          _ ≤ ‖(y : E)‖ ^ 2 / 2 := by linarith
    exact interior_maximal hball isOpen_ball (Metric.mem_ball_self hε)
  by_cases hF : F = ∅
  · apply interior_of_slack (1 / 4) (by norm_num)
    intro y hy
    apply htail (1 / 4) (by norm_num) y
    by_contra! hyR
    have hyF := (hFmem y).mpr ⟨hy, hyR⟩
    simp [hF] at hyF
  · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
    rcases Finset.exists_min_image F f hFne with ⟨y₀, hy₀F, hmin⟩
    let ε : ℝ := min (1 / 2) (f y₀ / 2)
    have hε : 0 < ε := lt_min (by norm_num) (div_pos (hfpos y₀ hy₀F) (by norm_num))
    apply interior_of_slack ε hε
    intro y hy
    by_cases hyR : ‖(y : E)‖ ≤ R
    · have hyF := (hFmem y).mpr ⟨hy, hyR⟩
      have hypos : 0 < ‖(y : E)‖ := norm_pos_iff.mpr (fun he => hy (Subtype.ext he))
      apply (le_div_iff₀ hypos).mp
      exact (min_le_right _ _).trans (by linarith [hfpos y₀ hy₀F, hmin y hyF])
    · exact htail ε (min_le_left _ _) y (lt_of_not_ge hyR)

/-- A point is in the Voronoi interior exactly when it strictly satisfies every
constraint indexed by a nonzero lattice point. -/
theorem mem_interior_voronoi_iff {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (x : E) :
    x ∈ interior (VC ℒ) ↔ ∀ y : ℒ, y ≠ 0 → ⟪x, (y : E)⟫_ℝ < ‖(y : E)‖ ^ 2 / 2 := by
  constructor
  · intro hx y hy0
    exact strict_of_interior_voronoi hx y hy0
  · intro h
    exact interior_voronoi_of_strict x h


/-- A Voronoi-cell point outside the interior satisfies some constraint with equality. -/
lemma exists_tight_of_voronoi_not_interior {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    {x : E} (hxV : x ∈ VC ℒ) (hxn : x ∉ interior (VC ℒ)) :
    ∃ y : ℒ, y ≠ 0 ∧ ⟪x, (y : E)⟫_ℝ = ‖(y : E)‖ ^ 2 / 2 := by
  classical
  have hnot : ¬ ∀ y : ℒ, y ≠ 0 → ⟪x, (y : E)⟫_ℝ < ‖(y : E)‖ ^ 2 / 2 := by
    intro hall
    exact hxn (interior_voronoi_of_strict x hall)
  push Not at hnot
  rcases hnot with ⟨y, hy0, hnotlt⟩
  have hle : ⟪x, (y : E)⟫_ℝ ≤ ‖(y : E)‖ ^ 2 / 2 := (Submission.Voronoi.mem_voronoi.mp hxV) y
  exact ⟨y, hy0, le_antisymm hle hnotlt⟩

/-- The relative boundary of the Voronoi cell (points of the closed cell outside its
interior) has Lebesgue measure zero: each such point lies on one of the countably
many affine hyperplanes `{x | ⟨x, y⟩ = ‖y‖²/2}`, `y ≠ 0`. -/
lemma volume_voronoi_boundary_zero {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] [Countable ℒ] :
    volume ((VC ℒ : Set E) \ interior (VC ℒ)) = 0 := by
  classical
  let S : Set E := {x : E | ∃ y : {y : ℒ // y ≠ 0},
      ⟪x, (y.1 : E)⟫_ℝ = ‖(y.1 : E)‖ ^ 2 / 2}
  have hsub : (VC ℒ : Set E) \ interior (VC ℒ) ⊆ S := by
    intro x hx
    rcases exists_tight_of_voronoi_not_interior (ℒ := ℒ) hx.1 hx.2 with ⟨y, hy0, ht⟩
    refine ⟨⟨y, hy0⟩, ?_⟩
    simpa using ht
  have hnull : volume S = 0 := by
    have hS : S = ⋃ y : {y : ℒ // y ≠ 0},
        {x : E | ⟪x, (y.1 : E)⟫_ℝ = ‖(y.1 : E)‖ ^ 2 / 2} := by
      ext x
      simp [S]
    rw [hS]
    rw [measure_iUnion_null]
    intro y
    have hz : volume {x : E | ⟪x - (0 : E), (y.1 : E)⟫_ℝ = ‖(y.1 : E)‖ ^ 2 / 2} = 0 :=
      Submission.VoronoiMeasure.hyperplane_measure_zero (p := (0 : E)) (h := (y.1 : E))
        (by
          intro hz
          exact y.2 (Subtype.ext hz))
    simpa using hz
  exact measure_mono_null hsub hnull



/-- If `x − y` lies in the interior of the Voronoi cell then `y` is the unique
closest lattice point to `x`, so `ψ(x) = x − y`. -/
lemma psi_eq_of_voronoi_interior {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (y : ℒ) (x : E)
    (h : x - (y : E) ∈ interior (VC ℒ)) : psi (ℒ := ℒ) x = x - (y : E) := by
  classical
  have hcvp : cvp (ℒ := ℒ) x = y := by
    by_contra hne
    let z : ℒ := cvp (ℒ := ℒ) x
    let u : E := x - (y : E)
    let w : ℒ := z - y
    have hw0 : w ≠ 0 := by
      dsimp [w, z]
      exact sub_ne_zero.mpr hne
    have hstrict := (mem_interior_voronoi_iff (ℒ := ℒ) u).mp h w hw0
    have hz_spec := cvp_spec (ℒ := ℒ) x y
    have hu_eq : ‖u - (w : E)‖ ^ 2 = ‖u‖ ^ 2 + ‖(w : E)‖ ^ 2 - 2 * ⟪u, (w : E)⟫_ℝ := by
      rw [norm_sub_sq_real]
      ring
    have hgt : ‖u‖ ^ 2 < ‖u - (w : E)‖ ^ 2 := by
      rw [hu_eq]
      nlinarith [hstrict]
    have hdist : ‖x - ((cvp (ℒ := ℒ) x : ℒ) : E)‖ ≤ ‖x - (y : E)‖ := hz_spec
    have hrewrite : ‖x - ((cvp (ℒ := ℒ) x : ℒ) : E)‖ = ‖u - (w : E)‖ := by
      have hargs : x - ((cvp (ℒ := ℒ) x : ℒ) : E) = u - (w : E) := by
        dsimp [u, w, z]
        abel
      exact congrArg (fun t : E => ‖t‖) hargs
    have hle_pow : ‖u - (w : E)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [hrewrite] at hdist
      dsimp [u] at hdist
      exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    exact (not_lt_of_ge hle_pow) hgt
  simp [psi, hcvp]



/-- The open translates of the Voronoi interior cover space almost everywhere: the
closed Voronoi translates tile (`isAddFundamentalDomain_voronoi`), and the relative
boundary of each translate is null. -/
lemma voronoi_interior_translates_cover_ae {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    [Countable ℒ] :
    volume ((univ : Set E) \ ⋃ y : ℒ, ((y : E) +ᵥ interior (VC ℒ))) = 0 := by
  classical
  let Ucl : Set E := ⋃ y : ℒ, ((y : E) +ᵥ (VC ℒ : Set E))
  let Uop : Set E := ⋃ y : ℒ, ((y : E) +ᵥ interior (VC ℒ))
  let Bnd : Set E := ⋃ y : ℒ, ((y : E) +ᵥ ((VC ℒ : Set E) \ interior (VC ℒ)))
  -- closed translates cover a.e. (they are a fundamental-domain tiling):
  let C : Set E := {x | ∃ y : ℒ, (y : ℒ) +ᵥ x ∈ (VC ℒ : Set E)}
  have hCnull : volume ((univ : Set E) \ C) = 0 := by
    have fund := Submission.VoronoiMeasure.isAddFundamentalDomain_voronoi (ℒ := ℒ)
    have hCae : (∀ᵐ x ∂(volume : Measure E), x ∈ C) := by
      filter_upwards [fund.ae_covers] with x hx
      rcases hx with ⟨g, hg⟩
      exact ⟨g, hg⟩
    have hset : {a : E | a ∉ C} = (univ : Set E) \ C := by
      ext a
      simp
    rw [← hset]
    exact ae_iff.mp hCae
  have hCsub : C ⊆ Ucl := by
    intro x hx
    rcases hx with ⟨y, hy⟩
    rw [Set.mem_iUnion]
    refine ⟨-y, ?_⟩
    rw [Set.mem_vadd_set]
    refine ⟨(y : ℒ) +ᵥ x, ?_, ?_⟩
    · simpa using hy
    · change (-(y : E)) + (((y : ℒ) +ᵥ x)) = x
      rw [Submission.VoronoiMeasure.lattice_vadd_apply]
      abel
  have hcv : volume ((univ : Set E) \ Ucl) = 0 := by
    refine measure_mono_null ?_ hCnull
    intro x hx
    exact ⟨hx.1, fun hxC => hx.2 (hCsub hxC)⟩
  -- boundary translates are null:
  have hbd : volume Bnd = 0 := by
    dsimp [Bnd]
    rw [measure_iUnion_null]
    intro y
    have hb0 : volume (((VC ℒ : Set E) \ interior (VC ℒ))) = 0 :=
      volume_voronoi_boundary_zero (ℒ := ℒ)
    simpa using (MeasureTheory.measure_vadd (μ := (volume : Measure E)) (c := (y : E))
      (((VC ℒ : Set E) \ interior (VC ℒ)))).trans hb0
  -- main inclusion:
  have hsub : (univ : Set E) \ Uop ⊆ ((univ : Set E) \ Ucl) ∪ Bnd := by
    intro x hx
    by_cases hxU : x ∈ Ucl
    · -- x ∈ Ucl but x ∉ Uop : x lies in some boundary translate
      rw [Set.mem_iUnion] at hxU
      rcases hxU with ⟨y, hy⟩
      rw [Set.mem_vadd_set] at hy
      rcases hy with ⟨v, hvV, hxeq⟩
      have hvnot : v ∉ interior (VC ℒ) := by
        intro hvInt
        apply hx.2
        rw [Set.mem_iUnion]
        refine ⟨y, ?_⟩
        rw [Set.mem_vadd_set]
        exact ⟨v, hvInt, hxeq⟩
      right
      rw [Set.mem_iUnion]
      refine ⟨y, ?_⟩
      rw [Set.mem_vadd_set]
      exact ⟨v, ⟨hvV, hvnot⟩, hxeq⟩
    · left
      exact ⟨hx.1, hxU⟩
  have hA0 : volume ((univ : Set E) \ Ucl) = 0 := hcv
  have hB0 : volume Bnd = 0 := hbd
  have hle : volume ((univ : Set E) \ Uop) ≤ volume ((univ : Set E) \ Ucl) + volume Bnd := by
    calc
      volume ((univ : Set E) \ Uop) ≤ volume (((univ : Set E) \ Ucl) ∪ Bnd) := measure_mono hsub
      _ ≤ volume ((univ : Set E) \ Ucl) + volume Bnd := measure_union_le _ _
  have hle0 : volume ((univ : Set E) \ Uop) ≤ 0 := by
    rw [hA0, hB0] at hle
    simpa using hle
  have h0 : volume ((univ : Set E) \ Uop) = 0 := le_antisymm hle0 zero_le
  simpa [Uop] using h0

/-- The open pieces `{x ∈ interior K | x − y ∈ interior (VC ℒ)}` (`y : ℒ`) of the
interior of any set `K` tile it up to a null set (the interiors of the Voronoi
translates cover space a.e.). -/
lemma pieces_cover_interior_ae {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] [Countable ℒ]
    (K : Set E) :
    volume (interior K \ ⋃ y : ℒ, (interior K ∩ {x : E | x - (y : E) ∈ interior (VC ℒ)})) = 0 := by
  classical
  have hcov := voronoi_interior_translates_cover_ae (ℒ := ℒ)
  have hsub : interior K \ ⋃ y : ℒ, (interior K ∩ {x : E | x - (y : E) ∈ interior (VC ℒ)}) ⊆
      (univ : Set E) \ ⋃ y : ℒ, ((y : E) +ᵥ interior (VC ℒ)) := by
    intro x hx
    rcases hx with ⟨hxin, hxnot⟩
    refine ⟨trivial, ?_⟩
    intro hxU
    rw [Set.mem_iUnion] at hxU
    rcases hxU with ⟨y, hyU⟩
    have hP : x ∈ interior K ∩ {x : E | x - (y : E) ∈ interior (VC ℒ)} := by
      refine ⟨hxin, ?_⟩
      rw [Set.mem_vadd_set] at hyU
      rcases hyU with ⟨v, hv, hxeq⟩
      have hxeq' : (y : E) + v = x := by
        simpa [vadd_eq_add] using hxeq
      have hv' : x - (y : E) = v := by
        rw [← hxeq']
        abel
      simpa [hv'] using hv
    rw [Set.mem_iUnion] at hxnot
    exact hxnot ⟨y, hP⟩
  exact measure_mono_null hsub hcov



/-- The open cell of the lattice point `y` (points whose difference with `y` lies in the
interior of the Voronoi cell): the open `y`-translate of `Int V`. -/
def openCell {ℒ : Submodule ℤ E} (y : ℒ) : Set E := {x : E | x - (y : E) ∈ interior (VC ℒ)}

/-- The `y`-piece of the interior of `K` (a "fundamental body" candidate). -/
def piece {ℒ : Submodule ℤ E} (K : Set E) (y : ℒ) : Set E := interior K ∩ openCell y

/-- The open cell is open. -/
lemma openCell_isOpen {ℒ : Submodule ℤ E} (y : ℒ) : IsOpen (openCell y) := by
  dsimp [openCell]
  exact isOpen_interior.preimage (continuous_id.sub continuous_const)


/-- `piece K y` is open (hence measurable). -/
lemma piece_isOpen {ℒ : Submodule ℤ E} (K : Set E) (y : ℒ) : IsOpen (piece K y) := by
  dsimp [piece]
  exact isOpen_interior.inter (openCell_isOpen y)

/-- `piece K y` is measurable. -/
lemma piece_measurableSet {ℒ : Submodule ℤ E} (K : Set E) (y : ℒ) :
    MeasurableSet (piece K y) :=
  (piece_isOpen K y).measurableSet

/-- The open cells of distinct lattice points are disjoint. -/
lemma openCell_disjoint {ℒ : Submodule ℤ E} [DiscreteTopology ℒ] (y z : ℒ) (hyz : y ≠ z) :
    Disjoint (openCell y) (openCell z) := by
  rw [Set.disjoint_left]
  intro x hxy hxz
  let u : E := x - (y : E)
  let w : ℒ := z - y
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hyz.symm
  have hu : u ∈ interior (VC ℒ) := by
    dsimp [openCell] at hxy
    simpa [u] using hxy
  have hstrict := (mem_interior_voronoi_iff (ℒ := ℒ) u).mp hu w hw0
  have huz : u - (w : E) ∈ (VC ℒ : Set E) := by
    have hEq : u - (w : E) = x - (z : E) := by
      dsimp [u, w]
      abel
    rw [hEq]
    dsimp [openCell] at hxz
    exact interior_subset hxz
  have hlen_le : ‖u - (w : E)‖ ≤ ‖u‖ := by
    have hmem := (Submission.VoronoiMeasure.mem_voronoi_iff_norm (ℒ := ℒ) (u - (w : E))).mp huz (-w)
    calc
      ‖u - (w : E)‖ ≤ ‖(u - (w : E)) - ((-w : ℒ) : E)‖ := by
        exact le_of_sq_le_sq hmem (norm_nonneg _)
      _ = ‖u‖ := by
        congr 1
        simp only [Submodule.coe_neg]
        abel
  have hsq_gt : ‖u‖ ^ 2 < ‖u - (w : E)‖ ^ 2 := by
    have hu_eq : ‖u - (w : E)‖ ^ 2 = ‖u‖ ^ 2 + ‖(w : E)‖ ^ 2 - 2 * ⟪u, (w : E)⟫_ℝ := by
      rw [norm_sub_sq_real]
      ring
    rw [hu_eq]
    nlinarith [hstrict]
  exact (not_le_of_gt hsq_gt) (pow_le_pow_left₀ (norm_nonneg (u - (w : E))) hlen_le 2)

/-- Membership in a piece. -/
lemma mem_piece_iff {ℒ : Submodule ℤ E} (K : Set E) (y : ℒ) (x : E) :
    x ∈ piece K y ↔ x ∈ interior K ∧ x - (y : E) ∈ interior (VC ℒ) := by
  rfl




noncomputable def psiCan (ℒ : Submodule ℤ E) (x : E) : E := by
  classical
  exact if h : ∃ y : ℒ, x ∈ openCell y then x - ((Classical.choose h : ℒ) : E) else x

/-- On the open cell of `y`, `psiCan` is the translation `x ↦ x − y`. -/
lemma psiCan_eq_translate_of_mem_openCell {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    {y : ℒ} {x : E} (hx : x ∈ openCell y) :
    psiCan ℒ x = x - (y : E) := by
  classical
  have h : ∃ y : ℒ, x ∈ openCell y := ⟨y, hx⟩
  let y₀ : ℒ := Classical.choose h
  have hy₀ : x ∈ openCell y₀ := Classical.choose_spec h
  have hy₀y : y₀ = y := by
    by_contra hne
    have hd := openCell_disjoint y₀ y hne
    exact (Set.disjoint_left.mp hd) hy₀ hx
  unfold psiCan
  rw [dite_eq_left h]
  congr 1
  dsimp [y₀] at hy₀y
  rw [hy₀y]

/-- On the complement of the union of the open cells, `psiCan` is the identity. -/
lemma psiCan_eq_self {ℒ : Submodule ℤ E}
    {x : E} (hx : x ∉ ⋃ y : ℒ, openCell y) :
    psiCan ℒ x = x := by
  classical
  have hnot : ¬ ∃ y : ℒ, x ∈ openCell y := by
    intro h
    exact hx (by
      rw [Set.mem_iUnion]
      exact ⟨Classical.choose h, Classical.choose_spec h⟩)
  unfold psiCan
  rw [dite_eq_right hnot]

/-- On the open Voronoi cell of `y`, `psiCan` agrees with `psi`. -/
lemma psiCan_eq_psi {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    {y : ℒ} {x : E} (hx : x ∈ openCell y) :
    psiCan ℒ x = psi (ℒ := ℒ) x := by
  rw [psiCan_eq_translate_of_mem_openCell hx]
  exact (psi_eq_of_voronoi_interior (ℒ := ℒ) y x (by
    dsimp [openCell] at hx
    exact hx)).symm

/-- `psiCan` shrinks the norm. -/
lemma norm_psiCan_le {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (x : E) : ‖psiCan ℒ x‖ ≤ ‖x‖ := by
  classical
  by_cases h : ∃ y : ℒ, x ∈ openCell y
  · rcases h with ⟨y, hy⟩
    rw [psiCan_eq_translate_of_mem_openCell hy]
    have hpsi : psi (ℒ := ℒ) x = x - (y : E) := psi_eq_of_voronoi_interior (ℒ := ℒ) y x hy
    rw [← hpsi]
    exact norm_psi_le (ℒ := ℒ) x
  · have hx : x ∉ ⋃ y : ℒ, openCell y := by
      intro hxmem
      rw [Set.mem_iUnion] at hxmem
      exact h hxmem
    rw [psiCan_eq_self (ℒ := ℒ) hx]

/-- The image of a piece under `psiCan` is the translate of the piece. -/
lemma psiCan_image_piece_eq {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (K : Set E) (A : Set E) (y : ℒ) :
    psiCan ℒ '' (A ∩ piece K y) = (fun x : E => x - (y : E)) '' (A ∩ piece K y) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxy : x ∈ openCell y := (mem_piece_iff K y x).mp hx.2 |>.2
    refine ⟨x, hx, ?_⟩
    exact (psiCan_eq_translate_of_mem_openCell hxy).symm
  · rintro ⟨x, hx, rfl⟩
    have hxy : x ∈ openCell y := (mem_piece_iff K y x).mp hx.2 |>.2
    refine ⟨x, hx, ?_⟩
    exact psiCan_eq_translate_of_mem_openCell hxy

private lemma psiCan_image_piece_translate {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (K A : Set E) (y : ℒ) :
    psiCan ℒ '' (A ∩ piece K y) = (-(y : E)) +ᵥ (A ∩ piece K y) := by
  rw [psiCan_image_piece_eq K A y]
  change _ = (fun x : E => -(y : E) + x) '' (A ∩ piece K y)
  simp only [sub_eq_add_neg, add_comm]

/-- The image of a piece has the same volume as the piece (it is a translate). -/
lemma volume_psiCan_image_piece {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (K A : Set E) (y : ℒ) :
    volume (psiCan ℒ '' (A ∩ piece K y)) = volume (A ∩ piece K y) := by
  rw [psiCan_image_piece_translate K A y]
  exact MeasureTheory.measure_vadd (μ := (volume : Measure E)) (-(y : E)) (A ∩ piece K y)




/-- Suppose the interior of `K` is disjoint from each nonzero lattice translate
of `K`. Intersecting two distinct Voronoi pieces with `A ⊆ interior K` gives
sets whose images under `psiCan` are disjoint. -/
lemma psiCan_image_piece_disjoint {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (K : Set E)
    (hK : ∀ y : ℒ, y ≠ 0 → Disjoint (interior K) (((y : E) +ᵥ K)))
    (A : Set E) (hA : A ⊆ interior K) (y z : ℒ) (hyz : y ≠ z) :
    Disjoint (psiCan ℒ '' (A ∩ piece K y)) (psiCan ℒ '' (A ∩ piece K z)) := by
  rw [Set.disjoint_left]
  intro w hwy hwz
  rcases hwy with ⟨a, ha, hwa⟩
  rcases hwz with ⟨b, hb, hwb⟩
  have hya : a ∈ interior K := hA ha.1
  have hyb : b ∈ interior K := hA hb.1
  have hpsia : psiCan ℒ a = psi (ℒ := ℒ) a := by
    exact psiCan_eq_psi (ℒ := ℒ) ((mem_piece_iff K y a).mp ha.2 |>.2)
  have hpsib : psiCan ℒ b = psi (ℒ := ℒ) b := by
    exact psiCan_eq_psi (ℒ := ℒ) ((mem_piece_iff K z b).mp hb.2 |>.2)
  have hpeq : psi (ℒ := ℒ) a = psi (ℒ := ℒ) b := by
    have hcan : psiCan ℒ a = psiCan ℒ b := hwa.trans hwb.symm
    rw [hpsia, hpsib] at hcan
    exact hcan
  have hab : a = b := psi_injective_on_interior (ℒ := ℒ) K hK hya hyb hpeq
  have hza : a ∈ openCell z := by
    have hbz : b ∈ openCell z := (mem_piece_iff K z b).mp hb.2 |>.2
    simpa [hab] using hbz
  have hya' : a ∈ openCell y := (mem_piece_iff K y a).mp ha.2 |>.2
  exact (Set.disjoint_left.mp (openCell_disjoint y z hyz)) hya' hza

/-- Measurability of the `psiCan`-image of a piece (it is a translate). -/
lemma measurableSet_psiCan_image_piece {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (K A : Set E) (y : ℒ) (hAm : MeasurableSet A) :
    MeasurableSet (psiCan ℒ '' (A ∩ piece K y)) := by
  rw [psiCan_image_piece_translate K A y]
  exact MeasurableSet.const_vadd (hAm.inter (piece_measurableSet K y)) (-(y : E))










/-- Per-piece substitution identity: on the `y`-piece `psiCan` is the translation
`x ↦ x − y`, so its integral over the piece equals the integral over its image. -/
lemma setIntegral_psiCan_piece {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (K : Set E) (y : ℒ) (F : E → ℝ) :
    (∫ x in (psiCan ℒ '' (piece K y)), F x) = ∫ x in (piece K y), F (psiCan ℒ x) := by
  let T : E → E := fun x => -(y : E) + x
  have hTmp : MeasurePreserving T volume volume := by
    dsimp [T]
    exact measurePreserving_add_left (μ := (volume : Measure E)) (-(y : E))
  have hTemb : MeasurableEmbedding T := by
    dsimp [T]
    simpa [vadd_eq_add] using (measurableEmbedding_const_vadd (G := E) (α := E) (c := (-(y : E))))
  have hTimage : T '' (piece K y) = psiCan ℒ '' (piece K y) := by
    change (-(y : E)) +ᵥ piece K y = _
    simpa only [Set.univ_inter] using
      (psiCan_image_piece_translate K (Set.univ : Set E) y).symm
  calc
    (∫ x in (psiCan ℒ '' (piece K y)), F x) = ∫ x in (T '' (piece K y)), F x := by
      rw [hTimage.symm]
    _ = ∫ x in (piece K y), F (T x) := by
      exact hTmp.setIntegral_image_emb hTemb F (piece K y)
    _ = ∫ x in (piece K y), F (psiCan ℒ x) := by
      refine setIntegral_congr_fun (piece_measurableSet K y) ?_
      intro x hx
      have hTψ : T x = psiCan ℒ x := by
        have hxy : x ∈ openCell y := (mem_piece_iff K y x).mp hx |>.2
        have hψ : psiCan ℒ x = x - (y : E) := psiCan_eq_translate_of_mem_openCell hxy
        rw [hψ]
        dsimp [T]
        abel
      exact congrArg F hTψ



/-- If `K \ interior K` has volume zero, integrals over `K` and `interior K` agree. -/
lemma setIntegral_eq_interior_of_null_boundary (K : Set E)
    (hKboundary : volume (K \ interior K) = 0) (F : E → ℝ) :
    (∫ x in K, F x) = ∫ x in (interior K), F x := by
  have hsub : interior K ⊆ K := interior_subset
  have hnull2 : volume (interior K \ K) = 0 := by
    have hdiff : interior K \ K = ∅ := Set.sdiff_eq_empty.mpr hsub
    rw [hdiff]
    simp
  have hset : K =ᵐ[volume] interior K := by
    rw [ae_eq_set]
    exact ⟨hKboundary, hnull2⟩
  exact setIntegral_congr_set hset



/-- Restriction over a disjoint measurable family: the restriction to the union is the
sum of the restrictions to the pieces. -/
lemma restrict_eq_sum_restrict_iUnion {ι : Type*} [Countable ι] {s : ι → Set E}
    (hmeas : ∀ i : ι, MeasurableSet (s i))
    (hdisj : Pairwise (Function.onFun Disjoint s)) :
    volume.restrict (⋃ i, s i) = Measure.sum (fun i : ι => volume.restrict (s i)) := by
  refine Measure.ext ?_
  intro T hTmeas
  rw [Measure.sum_apply (fun i : ι => volume.restrict (s i)) hTmeas]
  rw [Measure.restrict_apply hTmeas]
  rw [Set.inter_iUnion]
  rw [measure_iUnion (by
    intro i j hij
    change Disjoint (T ∩ s i) (T ∩ s j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact (Set.disjoint_left.mp (hdisj hij)) hxi.2 hxj.2)
    (by
      intro i
      exact hTmeas.inter (hmeas i))]
  apply tsum_congr
  intro i
  rw [Measure.restrict_apply hTmeas]

/-- The pieces of the interior of `K` give a decomposition of the restricted volume. -/
lemma restrict_eq_sum_restrict_piece {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    [Countable ℒ] (K : Set E) :
    volume.restrict (interior K) = Measure.sum (fun y : ℒ => volume.restrict (piece K y)) := by
  classical
  have hleft : volume ((interior K) \ ⋃ y : ℒ, piece K y) = 0 := by
    simpa [piece, openCell] using (pieces_cover_interior_ae (ℒ := ℒ) K)
  have hsubU : (⋃ y : ℒ, piece K y) ⊆ interior K := by
    intro x hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨y, hy⟩
    exact (mem_piece_iff K y x).mp hy |>.1
  have hnull2 : volume ((⋃ y : ℒ, piece K y) \ interior K) = 0 := by
    have hdiff : (⋃ y : ℒ, piece K y) \ interior K = ∅ := Set.sdiff_eq_empty.mpr hsubU
    rw [hdiff]
    simp
  have hset : interior K =ᵐ[volume] ⋃ y : ℒ, piece K y := by
    rw [ae_eq_set]
    exact ⟨hleft, hnull2⟩
  calc
    volume.restrict (interior K) = volume.restrict (⋃ y : ℒ, piece K y) :=
      Measure.restrict_congr_set hset
    _ = Measure.sum (fun y : ℒ => volume.restrict (piece K y)) :=
      restrict_eq_sum_restrict_iUnion (piece_measurableSet K) (fun y z hyz =>
        (openCell_disjoint y z hyz).mono Set.inter_subset_right Set.inter_subset_right)

/-- For a countable discrete lattice, the integral of `H` over `interior K` is the sum of
its integrals over the open Voronoi pieces, provided `H` is integrable on `interior K`. -/
lemma setIntegral_eq_tsum_pieces {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    [Countable ℒ] (K : Set E) (H : E → ℝ)
    (hH : IntegrableOn H (interior K)) :
    (∫ x in (interior K), H x) = ∑' y : ℒ, ∫ x in (piece K y), H x := by
  have hrest := restrict_eq_sum_restrict_piece (ℒ := ℒ) K
  have hHsum : Integrable H (Measure.sum (fun y : ℒ => volume.restrict (piece K y))) := by
    rw [← hrest]
    exact hH
  calc
    (∫ x in (interior K), H x) = ∫ x, H x ∂(volume.restrict (interior K)) := by rfl
    _ = ∫ x, H x ∂(Measure.sum (fun y : ℒ => volume.restrict (piece K y))) := by rw [hrest]
    _ = ∑' y : ℒ, ∫ x, H x ∂(volume.restrict (piece K y)) := integral_sum_measure hHsum
    _ = ∑' y : ℒ, ∫ x in (piece K y), H x := by
      apply tsum_congr
      intro y
      rfl



/-- If `F` is non-increasing as a function of the norm, then `F x ≤ F (psiCan ℒ x)`
because `‖psiCan ℒ x‖ ≤ ‖x‖`. -/
lemma F_le_psiCan {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (F : E → ℝ)
    (hFmono : ∀ a b, ‖a‖ ≤ ‖b‖ → F b ≤ F a) (x : E) :
    F x ≤ F (psiCan ℒ x) := by
  exact hFmono (psiCan ℒ x) x (norm_psiCan_le (ℒ := ℒ) x)

/-- If `F` is non-increasing in the radius and both `F` and `F ∘ psiCan` are
integrable on `interior K`, the integral of `F` there is at most that of
`F ∘ psiCan`. -/
lemma setIntegral_le_psiCan {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (K : Set E) (F : E → ℝ)
    (hFmono : ∀ a b, ‖a‖ ≤ ‖b‖ → F b ≤ F a)
    (hFint : IntegrableOn F (interior K))
    (hFψint : IntegrableOn (fun x => F (psiCan ℒ x)) (interior K)) :
    (∫ x in (interior K), F x) ≤ ∫ x in (interior K), F (psiCan ℒ x) := by
  exact setIntegral_mono hFint hFψint (fun x => F_le_psiCan (ℒ := ℒ) F hFmono x)



/-- The restriction to the union of the `psiCan`-images of the pieces is the sum of the
restrictions to the individual images. -/
lemma restrict_eq_sum_restrict_image_piece {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    [Countable ℒ] (K : Set E)
    (hK : ∀ y : ℒ, y ≠ 0 → Disjoint (interior K) (((y : E) +ᵥ K))) :
    volume.restrict (⋃ y : ℒ, (psiCan ℒ '' (piece K y))) =
      Measure.sum (fun y : ℒ => volume.restrict (psiCan ℒ '' (piece K y))) := by
  classical
  let Q : ℒ → Set E := fun y => psiCan ℒ '' (piece K y)
  have hQmeas (y : ℒ) : MeasurableSet (Q y) := by
    dsimp [Q]
    have hm := measurableSet_psiCan_image_piece K (Set.univ : Set E) y
      (MeasurableSet.univ : MeasurableSet (Set.univ : Set E))
    -- hm : MeasurableSet (psiCan ℒ '' (univ ∩ piece K y))
    simpa using hm
  have hsub (w : ℒ) : piece K w ⊆ interior K := by
    intro x hx
    exact (mem_piece_iff K w x).mp hx |>.1
  have hQdisj : Pairwise (Function.onFun Disjoint Q) := by
    intro y z hyz
    change Disjoint (psiCan ℒ '' (piece K y)) (psiCan ℒ '' (piece K z))
    have hd := psiCan_image_piece_disjoint (ℒ := ℒ) K hK (interior K) (fun x hx => hx) y z hyz
    have heq₁ : psiCan ℒ '' (interior K ∩ piece K y) = psiCan ℒ '' (piece K y) := by
      congr 1
      exact Set.inter_eq_right.mpr (hsub y)
    have heq₂ : psiCan ℒ '' (interior K ∩ piece K z) = psiCan ℒ '' (piece K z) := by
      congr 1
      exact Set.inter_eq_right.mpr (hsub z)
    rw [heq₁, heq₂] at hd
    exact hd
  simpa [Q] using restrict_eq_sum_restrict_iUnion hQmeas hQdisj



/-- The radial Gaussian integrand `F(x) = tⁿ · exp(-π(t‖x‖)²)`. For `t > 0`,
it is the density for Gaussian mass at scale `1/t`. -/
noncomputable def gaussianF (t : ℝ) : E → ℝ :=
  fun x => (t : ℝ) ^ n * rexp (-Real.pi * (t * ‖x‖) ^ 2)

/-- `gaussianF t` is nonnegative (for `t ≥ 0`). -/
lemma gaussianF_nonneg (t : ℝ) (ht : 0 ≤ t) (x : E) :
    0 ≤ gaussianF t x := by
  dsimp [gaussianF]
  exact mul_nonneg (pow_nonneg ht n) (le_of_lt (Real.exp_pos _))

/-- For `t ≥ 0`, `gaussianF t` is non-increasing in the radius:
`‖a‖ ≤ ‖b‖` implies `gaussianF t b ≤ gaussianF t a`. -/
lemma gaussianF_mono (t : ℝ) (ht : 0 ≤ t) {a b : E} (hab : ‖a‖ ≤ ‖b‖) :
    gaussianF t b ≤ gaussianF t a := by
  dsimp [gaussianF]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht n)
  have hsq : (t * ‖a‖) ^ 2 ≤ (t * ‖b‖) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) hab 2) (sq_nonneg t)]
  exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos.le, hsq])

/-- `gaussianF t` is integrable on the whole space (for `t > 0`). -/
lemma gaussianF_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : E => gaussianF t x) := by
  have hs : 0 < (1 : ℝ) / t := one_div_pos.mpr ht
  have hg : Integrable (fun x : E => rexp (-Real.pi * ‖x‖ ^ 2 / (1 / t) ^ 2)) :=
    Submission.VoronoiMeasure.gaussian_integrable (1 / t) hs
  have hEq : (fun x : E => gaussianF t x) =
      fun x : E => (t : ℝ) ^ n * rexp (-Real.pi * ‖x‖ ^ 2 / (1 / t) ^ 2) := by
    funext x
    dsimp [gaussianF]
    have hsq : (t * ‖x‖) ^ 2 = ‖x‖ ^ 2 / (1 / t) ^ 2 := by
      field_simp [ht.ne']
    rw [hsq]
    congr 1
    ring
  rw [hEq]
  exact hg.const_mul ((t : ℝ) ^ n)



/-- The images of the pieces under `psiCan` lie in the Voronoi cell. -/
lemma image_piece_subset_voronoi {ℒ : Submodule ℤ E} [DiscreteTopology ℒ]
    (K : Set E) :
    (⋃ y : ℒ, (psiCan ℒ '' (piece K y))) ⊆ (VC ℒ : Set E) := by
  intro x hx
  rw [Set.mem_iUnion] at hx
  rcases hx with ⟨y, hy⟩
  rcases hy with ⟨a, ha, rfl⟩
  -- a ∈ piece K y: psiCan a = a − y ∈ interior (VC ℒ) ⊆ VC
  have hxy : a ∈ openCell y := (mem_piece_iff K y a).mp ha |>.2
  have hψ : psiCan ℒ a = a - (y : E) := psiCan_eq_translate_of_mem_openCell hxy
  rw [hψ]
  exact interior_subset hxy
















end Submission.Cvp
