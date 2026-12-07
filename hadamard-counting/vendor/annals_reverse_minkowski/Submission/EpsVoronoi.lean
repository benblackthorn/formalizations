-- Modified for the Hadamard counting supplement. `norm_lower_image` and `inner_dev_le`
-- omit `0 ≤ ε`, and `scale_left_ge` omits `ε ≤ 1 / 2`. The call to
-- `smul_add_ball_subset_smul` omits the origin-membership and radius-nonnegativity arguments.
-- Modified for the Hadamard counting supplement to use direct proof imports.
-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Voronoi
public import Submission.Commons.Analysis.Convex.smul_add_ball_subset_smul

@[expose] public section

open Module Real MeasureTheory Matrix
open MeasureTheory MeasureTheory.Measure
open scoped Real BigOperators Pointwise InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Voronoi cells under small linear perturbations

Let `V` be the Voronoi cell of a lattice, with `closedBall 0 r ⊆ V` and
`V ⊆ closedBall 0 R` for `r > 0`. If `‖A x - x‖ ≤ ε ‖x‖` for every `x`,
then `image_cell_subset_scale` gives `A '' V ⊆ (1 + ε R/r) • V`.
The module also proves inclusions for the Voronoi cell of the mapped submodule,
identified by `voronoi_map_lattice`, and bounds the volume of the shell between
two dilates of `V`.
-/

namespace Submission.EpsVoronoi

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "VC" => Submission.Voronoi.voronoi

/-- The origin lies in the Voronoi cell. -/
lemma zero_mem_voronoi (ℒ : Submodule ℤ E) : (0 : E) ∈ VC ℒ := by
  rw [Submission.Voronoi.mem_voronoi]
  intro y
  simp only [inner_zero_left]
  exact div_nonneg (sq_nonneg ‖(y : E)‖) (by norm_num)

/-- If `v ∈ K` and `‖x - v‖ ≤ ε`, then `x ∈ K +ᵥ Metric.closedBall 0 ε`. -/
lemma mem_vadd_ball (K : Set E) {v x : E} {ε : ℝ} (hv : v ∈ K) (h : ‖x - v‖ ≤ ε) :
    x ∈ K +ᵥ Metric.closedBall (0 : E) ε := by
  refine ⟨v, hv, x - v, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact h
  · abel

/-- Suppose the Voronoi cell contains the closed ball of radius `r > 0` and lies in the
closed ball of radius `R`, both centred at zero. If `‖A x - x‖ ≤ ε‖x‖` for all `x`
and `ε ≥ 0`, the image cell lies in the `(1 + εR/r)`-scaled cell. -/
theorem image_cell_subset_scale {ℒ : Submodule ℤ E} (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R)
    (hball : Metric.closedBall (0 : E) r ⊆ VC ℒ)
    (hcell : VC ℒ ⊆ Metric.closedBall (0 : E) R)
    (A : E →ₗ[ℝ] E) (ε : ℝ) (hε0 : 0 ≤ ε) (hA : ∀ x, ‖A x - x‖ ≤ ε * ‖x‖) :
    A '' VC ℒ ⊆ (1 + ε * R / r) • VC ℒ := by
  intro x hx
  rw [Set.mem_image] at hx
  rcases hx with ⟨v, hv, hxeq⟩
  have hvR : ‖v‖ ≤ R := by
    have hb := Metric.mem_closedBall.mp (hcell hv)
    simpa [dist_eq_norm] using hb
  have hAv : ‖A v - v‖ ≤ ε * R := by
    calc
      ‖A v - v‖ ≤ ε * ‖v‖ := hA v
      _ ≤ ε * R := mul_le_mul_of_nonneg_left hvR hε0
  let t : ℝ := ε * R / r
  have htr : t * r = ε * R := by
    dsimp [t]
    field_simp [ne_of_gt hr]
  have hsum : x ∈ VC ℒ +ᵥ Metric.closedBall (0 : E) (t * r) := by
    rw [← hxeq]
    exact mem_vadd_ball (VC ℒ) (v := v) (x := A v) (ε := t * r) hv (by simpa [htr] using hAv)
  have hinc : VC ℒ +ᵥ Metric.closedBall (0 : E) (t * r) ⊆ (1 + t) • VC ℒ := by
    have ht0 : 0 ≤ t := by
      dsimp [t]
      exact div_nonneg (mul_nonneg hε0 hR) (le_of_lt hr)
    have hcm := Commons.Analysis.Convex.smul_add_ball_subset_smul (n := n) (C := VC ℒ)
      (t₁ := 1) (t₂ := 1 + t)
      (Submission.Voronoi.voronoi_convex ℒ)
      (ht₁ := by norm_num) (ht := by linarith [ht0]) hball
    have hrad : (1 + t - 1) * r = t * r := by ring
    simpa [hrad] using hcm
  exact hinc hsum



/-! ## Applying the scaled inclusion to a perturbed basis

For a discrete stable lattice, `StableLattices.half_ball_subset_voronoi_of_stable` puts
`closedBall 0 (1/2)` inside the Voronoi cell. For a full-rank lattice with a finite integer
basis `b`, `CoveringRadius.voronoi_subset_closedBall_basis` puts the cell inside
`closedBall 0 R(b)`, where `R(b) = Σᵢ ‖bᵢ‖`.
For any perturbation matrix `M` there is a Lipschitz constant `L` for `x ↦ mvec M x`
(`ShapeDeriv.mvec_bound`), and `mvec (1 + M) x = x + mvec M x` (`ShapeDeriv.path_eq`), so
`‖mvec (1+M) x − x‖ ≤ L‖x‖`; the eps-inclusion `image_cell_subset_scale` applies with
`r = 1/2`, `R = R(b)`, `ε = L`.  These choices give the hypotheses of the generic inclusion. -/




/-!
## Lower inclusion for the cell of the mapped submodule

The set `voronoiImage A ℒ` is specified by the half-space inequalities for vectors
`A z` with `z ∈ ℒ`. The equality `voronoi_map_lattice` identifies it with the Voronoi
cell of the mapped submodule. When `0 ≤ ε ≤ 1/2`, `‖A x - x‖ ≤ ε ‖x‖`,
`V ⊆ closedBall 0 R` with `R ≥ 0`, and nonzero lattice vectors have norm at least `r > 0`, the
half-space estimate gives `((1-ε)² / (1 + 2εR/r)) • V ⊆ voronoiImage A ℒ`.
-/

/-- the Voronoi cell of the `A`-image of `ℒ` (paper `V(A·Λ)`) -/
def voronoiImage (A : E →ₗ[ℝ] E) (ℒ : Submodule ℤ E) : Set E :=
  {x | ∀ z : ℒ, ⟪x, A (z : E)⟫_ℝ ≤ ‖A (z : E)‖ ^ 2 / 2}

/-- membership in the Voronoi cell of the image lattice -/
lemma mem_voronoiImage {A : E →ₗ[ℝ] E} {ℒ : Submodule ℤ E} {x : E} :
    x ∈ voronoiImage A ℒ ↔ ∀ z : ℒ, ⟪x, A (z : E)⟫_ℝ ≤ ‖A (z : E)‖ ^ 2 / 2 := by
  rfl

/-- ‖A z‖ ≥ (1−ε)‖z‖ from ‖A z − z‖ ≤ ε‖z‖. -/
lemma norm_lower_image (ε : ℝ)
    {A : E →ₗ[ℝ] E} (hA : ∀ w : E, ‖A w - w‖ ≤ ε * ‖w‖) (z : E) :
    (1 - ε) * ‖z‖ ≤ ‖A z‖ := by
  have htri : ‖z‖ ≤ ‖A z‖ + ‖A z - z‖ := by
    calc
      ‖z‖ = ‖A z + (z - A z)‖ := by
        congr 1
        abel
      _ ≤ ‖A z‖ + ‖z - A z‖ := norm_add_le _ _
      _ = ‖A z‖ + ‖A z - z‖ := by rw [norm_sub_rev]
  have hb : ‖A z - z‖ ≤ ε * ‖z‖ := hA z
  linarith

/-- If `‖A w − w‖ ≤ ε ‖w‖` for every `w`, then `⟨A z − z, x⟩ ≤ ε ‖z‖ ‖x‖`. -/
lemma inner_dev_le (ε : ℝ)
    {A : E →ₗ[ℝ] E} (hA : ∀ w : E, ‖A w - w‖ ≤ ε * ‖w‖) (z x : E) :
    ⟪A z - z, x⟫_ℝ ≤ ε * ‖z‖ * ‖x‖ := by
  calc
    ⟪A z - z, x⟫_ℝ ≤ |⟪A z - z, x⟫_ℝ| := le_abs_self _
    _ ≤ ‖A z - z‖ * ‖x‖ := abs_real_inner_le_norm (A z - z) x
    _ ≤ (ε * ‖z‖) * ‖x‖ := mul_le_mul_of_nonneg_right (hA z) (norm_nonneg x)
    _ = ε * ‖z‖ * ‖x‖ := by ring

/-- **The α-homothety half-space estimate.**  Assume `0 < r ≤ λ₁`, `R ≥ 0`, `0 ≤ ε ≤ 1/2` and
`‖A w - w‖ ≤ ε ‖w‖` for every `w`. For `x ∈ V(ℒ)` with `‖x‖ ≤ R` and `0 ≠ z ∈ ℒ`,
`⟨A z, x⟩ ≤ (‖A z‖²/2)·(1 + 2εR/r)/(1−ε)²`. -/
lemma halfspace_perturbed (r R ε : ℝ) (hr : 0 < r) (hR0 : 0 ≤ R) (hε1 : ε ≤ 1 / 2)
    (hε0 : 0 ≤ ε)
    {ℒ : Submodule ℤ E} {A : E →ₗ[ℝ] E}
    (hlam : ∀ z : ℒ, z ≠ 0 → r ≤ ‖(z : E)‖)
    (hA : ∀ w : E, ‖A w - w‖ ≤ ε * ‖w‖)
    {x : E} (hx : x ∈ VC ℒ) (hxR : ‖x‖ ≤ R) {z : ℒ} (hz : z ≠ 0) :
    ⟪A (z : E), x⟫_ℝ ≤ ‖A (z : E)‖ ^ 2 / 2 * ((1 + 2 * ε * R / r) / (1 - ε) ^ 2) := by
  let w : ℝ := ‖(z : E)‖
  have hwr : r ≤ w := by
    dsimp [w]
    exact hlam z hz
  have hwpos : 0 < w := lt_of_lt_of_le hr hwr
  have h1em : 0 < 1 - ε := by linarith
  have hβ : 0 ≤ (1 + 2 * ε * R / r) / (1 - ε) ^ 2 := by
    have hnum : 0 ≤ 1 + 2 * ε * R / r := by
      have hn : 0 ≤ 2 * ε * R / r := by
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε0) hR0) (le_of_lt hr)
      linarith
    exact div_nonneg hnum (sq_nonneg (1 - ε))
  have hcell := (Submission.Voronoi.mem_voronoi (ℒ := ℒ)).mp hx
  have hzx : ⟪(z : E), x⟫_ℝ ≤ w ^ 2 / 2 := by
    rw [real_inner_comm]
    have hc := hcell z
    simpa [w] using hc
  have hdev : ⟪A (z : E) - (z : E), x⟫_ℝ ≤ ε * w * R := by
    have h1 := inner_dev_le ε hA (z : E) x
    calc
      ⟪A (z : E) - (z : E), x⟫_ℝ ≤ ε * ‖(z : E)‖ * ‖x‖ := h1
      _ = ε * w * ‖x‖ := by dsimp [w]
      _ ≤ ε * w * R := by
        exact mul_le_mul_of_nonneg_left hxR (mul_nonneg hε0 (by positivity : 0 ≤ w))
  have hmain : ⟪A (z : E), x⟫_ℝ ≤ w ^ 2 / 2 + ε * w * R := by
    have hdec : ⟪A (z : E), x⟫_ℝ = ⟪(z : E), x⟫_ℝ + ⟪A (z : E) - (z : E), x⟫_ℝ := by
      rw [show A (z : E) = (z : E) + (A (z : E) - (z : E)) by abel]
      rw [inner_add_left]
      simp
    rw [hdec]
    nlinarith [hzx, hdev]
  have hl := norm_lower_image ε hA (z : E)
  have hsq : (1 - ε) ^ 2 * w ^ 2 ≤ ‖A (z : E)‖ ^ 2 := by
    have h1n : 0 ≤ (1 - ε) * w := mul_nonneg (le_of_lt h1em) (le_of_lt hwpos)
    have habs : |(1 - ε) * w| ≤ |‖A (z : E)‖| := by
      rw [abs_of_nonneg h1n, abs_of_nonneg (norm_nonneg _)]
      dsimp [w] at hl ⊢
      exact hl
    have hs := sq_le_sq.mpr habs
    have h : ((1 - ε) * w) ^ 2 = (1 - ε) ^ 2 * w ^ 2 := by ring
    rwa [h] at hs
  have hrec : w⁻¹ ≤ r⁻¹ := by
    simpa using (one_div_le_one_div_of_le hr hwr)
  have hmain2 : w ^ 2 / 2 + ε * w * R ≤ w ^ 2 / 2 * (1 + 2 * ε * R / r) := by
    calc
      w ^ 2 / 2 + ε * w * R = w ^ 2 / 2 * (1 + (2 * ε * R / w)) := by
        field_simp [hwpos.ne']
      _ ≤ w ^ 2 / 2 * (1 + 2 * ε * R / r) := by
        have h2 : (2 * ε * R) / w ≤ (2 * ε * R) / r := by
          have h2' : (2 * ε * R) * w⁻¹ ≤ (2 * ε * R) * r⁻¹ :=
            mul_le_mul_of_nonneg_left hrec (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε0) hR0)
          simpa [div_eq_mul_inv] using h2'
        have h12 : 1 + 2 * ε * R / w ≤ 1 + 2 * ε * R / r := add_le_add (le_rfl : (1 : ℝ) ≤ 1) h2
        exact mul_le_mul_of_nonneg_left h12 (by positivity)
  have hfin : w ^ 2 / 2 * (1 + 2 * ε * R / r) ≤ ‖A (z : E)‖ ^ 2 / 2 * ((1 + 2 * ε * R / r) / (1 - ε) ^ 2) := by
    calc
      w ^ 2 / 2 * (1 + 2 * ε * R / r)
          = ((1 - ε) ^ 2 * w ^ 2) / 2 * ((1 + 2 * ε * R / r) / (1 - ε) ^ 2) := by
            field_simp [ne_of_gt h1em]
      _ ≤ ‖A (z : E)‖ ^ 2 / 2 * ((1 + 2 * ε * R / r) / (1 - ε) ^ 2) := by
            have hh : ((1 - ε) ^ 2 * w ^ 2) / 2 ≤ ‖A (z : E)‖ ^ 2 / 2 := by nlinarith [hsq]
            exact mul_le_mul_of_nonneg_right hh hβ
  nlinarith [hmain, hmain2, hfin]

/-- scaled cell vectors lie in the Voronoi cell of the A-image lattice -/
lemma scale_mem_voronoiImage (r R ε : ℝ) (hr : 0 < r) (hR0 : 0 ≤ R) (hε1 : ε ≤ 1 / 2)
    (hε0 : 0 ≤ ε)
    {ℒ : Submodule ℤ E} {A : E →ₗ[ℝ] E}
    (hlam : ∀ z : ℒ, z ≠ 0 → r ≤ ‖(z : E)‖)
    (hA : ∀ w : E, ‖A w - w‖ ≤ ε * ‖w‖)
    {x : E} (hx : x ∈ VC ℒ) (hxR : ‖x‖ ≤ R) :
    (((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) • x) ∈ voronoiImage A ℒ := by
  rw [mem_voronoiImage]
  intro z
  by_cases hz : z = 0
  · subst z
    simp
  · have hp := halfspace_perturbed r R ε hr hR0 hε1 hε0 hlam hA hx hxR hz
    have hdenpos : 0 < 1 + 2 * ε * R / r := by
      have hn : 0 ≤ 2 * ε * R / r := div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε0) hR0) (le_of_lt hr)
      linarith
    have hs0 : 0 ≤ (1 - ε) ^ 2 / (1 + 2 * ε * R / r) := div_nonneg (sq_nonneg (1 - ε)) (le_of_lt hdenpos)
    have hcom : ⟪(((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) • x), A (z : E)⟫_ℝ
        = ((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) * ⟪x, A (z : E)⟫_ℝ := by
      rw [real_inner_smul_left]
    calc
      ⟪(((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) • x), A (z : E)⟫_ℝ
          = ((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) * ⟪x, A (z : E)⟫_ℝ := hcom
      _ ≤ ((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) *
            (‖A (z : E)‖ ^ 2 / 2 * ((1 + 2 * ε * R / r) / (1 - ε) ^ 2)) := by
            have hcom2 : ⟪x, A (z : E)⟫_ℝ = ⟪A (z : E), x⟫_ℝ := (real_inner_comm x (A (z : E))).symm
            rw [hcom2]
            exact mul_le_mul_of_nonneg_left hp hs0
      _ = ‖A (z : E)‖ ^ 2 / 2 := by
            have hden1 : (1 - ε) ^ 2 ≠ 0 := by
              have h1n : 1 - ε ≠ 0 := by linarith
              exact pow_ne_zero 2 h1n
            have hden2 : 1 + 2 * ε * R / r ≠ 0 := ne_of_gt hdenpos
            have hrp : 0 < r + 2 * ε * R := by
              have h2εR : 0 ≤ 2 * ε * R := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε0) hR0
              nlinarith
            have h1ε : 1 - ε ≠ 0 := by linarith
            have hsb : ((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) * ((1 + 2 * ε * R / r) / (1 - ε) ^ 2) = 1 := by
              field_simp [h1ε, hden2, ne_of_gt hr, ne_of_gt hrp]
            calc
              ((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) * (‖A (z : E)‖ ^ 2 / 2 * ((1 + 2 * ε * R / r) / (1 - ε) ^ 2))
                  = (((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) * ((1 + 2 * ε * R / r) / (1 - ε) ^ 2)) * (‖A (z : E)‖ ^ 2 / 2) := by ring
              _ = 1 * (‖A (z : E)‖ ^ 2 / 2) := by rw [hsb]
              _ = ‖A (z : E)‖ ^ 2 / 2 := by ring

/-- **Lower scaled inclusion for the Voronoi cell of the image lattice.**
`( (1−ε)²/(1+2εR/r) ) · V(ℒ) ⊆ V(A·ℒ)`. -/
theorem scaled_cell_subset_voronoiImage (r R ε : ℝ) (hr : 0 < r) (hR0 : 0 ≤ R)
    (hε1 : ε ≤ 1 / 2) (hε0 : 0 ≤ ε)
    {ℒ : Submodule ℤ E} {A : E →ₗ[ℝ] E}
    (hlam : ∀ z : ℒ, z ≠ 0 → r ≤ ‖(z : E)‖)
    (hA : ∀ w : E, ‖A w - w‖ ≤ ε * ‖w‖)
    (hcell : VC ℒ ⊆ Metric.closedBall (0 : E) R) :
    (((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) • VC ℒ) ⊆ voronoiImage A ℒ := by
  intro x hx
  rw [Set.mem_smul_set] at hx
  rcases hx with ⟨w, hw, hxeq⟩
  rw [← hxeq]
  have hwR : ‖w‖ ≤ R := by
    have hb := Metric.mem_closedBall.mp (hcell hw)
    simpa [dist_eq_norm] using hb
  exact scale_mem_voronoiImage r R ε hr hR0 hε1 hε0 hlam hA (hx := hw) (hxR := hwR)












lemma scale_left_ge (r R ε : ℝ) (hr : 0 < r) (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε) :
    1 - (4 + 4 * (R / r)) * ε ≤ (1 - ε) ^ 2 / (1 + 2 * ε * R / r) := by
  let t : ℝ := R / r
  let ν : ℝ := 4 + 4 * t
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg hR0 (le_of_lt hr)
  have hd : 0 < 1 + 2 * ε * t := by
    have h1 : 0 ≤ 2 * ε * t := mul_nonneg (mul_nonneg (by norm_num) hε0) ht0
    nlinarith
  have hν0 : 0 ≤ ν := by
    dsimp [ν]
    nlinarith
  have h1m : 1 - ν * ε ≤ 1 := by nlinarith [hε0, hν0]
  have h2t0 : 0 ≤ 2 * ε * t := mul_nonneg (mul_nonneg (by norm_num) hε0) ht0
  have hsplit : (1 - ν * ε) * (1 + 2 * ε * t) ≤ (1 - ν * ε) + 2 * ε * t := by
    calc
      (1 - ν * ε) * (1 + 2 * ε * t) = (1 - ν * ε) + (1 - ν * ε) * (2 * ε * t) := by ring
      _ ≤ (1 - ν * ε) + 2 * ε * t := by
        exact add_le_add (le_rfl : (1 - ν * ε) ≤ (1 - ν * ε))
          (by simpa using mul_le_mul_of_nonneg_right h1m h2t0)
  have htail : (1 - ν * ε) + 2 * ε * t ≤ 1 - 2 * ε + ε ^ 2 := by
    dsimp [ν]
    nlinarith [sq_nonneg ε, hε0, ht0]
  have hsqeq : 1 - 2 * ε + ε ^ 2 = (1 - ε) ^ 2 := by ring
  have hmain : (1 - ν * ε) * (1 + 2 * ε * t) ≤ (1 - ε) ^ 2 := by
    have h1 := le_trans hsplit htail
    rwa [hsqeq] at h1
  have hdiv : 1 - ν * ε ≤ (1 - ε) ^ 2 / (1 + 2 * ε * t) := by
    exact (le_div_iff₀ hd).2 hmain
  have hden_eq : 1 + 2 * ε * R / r = 1 + 2 * ε * (R / r) := by
    field_simp [ne_of_gt hr]
  have hgoal : 1 - (4 + 4 * (R / r)) * ε ≤ (1 - ε) ^ 2 / (1 + 2 * ε * (R / r)) := by
    simpa [ν, t] using hdiv
  rwa [hden_eq.symm] at hgoal




lemma smul_subset_smul_of_le {V : Set E} (hC : Convex ℝ V) (h0 : (0 : E) ∈ V)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) : a • V ⊆ b • V := by
  intro x hx
  rw [Set.mem_smul_set] at hx ⊢
  rcases hx with ⟨v, hv, hxeq⟩
  by_cases hb : b = 0
  · subst b
    have ha0' : a = 0 := by nlinarith
    subst a
    refine ⟨v, hv, ?_⟩
    exact hxeq
  · have hbpos : 0 < b := by
      have : b ≤ 0 ∨ 0 ≤ b := le_total b 0
      rcases this with hle | hge
      · have : b = 0 := by nlinarith [hle, hab, ha0]
        exact (hb this).elim
      · exact lt_of_le_of_ne hge (Ne.symm hb)
    have hc : (a / b) • v ∈ V := by
      have hc0 : 0 ≤ a / b := div_nonneg ha0 (le_of_lt hbpos)
      have hc1 : a / b ≤ 1 := by
        rw [div_le_one hbpos]
        exact hab
      have hm := hC h0 hv (by linarith : 0 ≤ 1 - a / b) hc0 (by linarith : (1 - a / b) + a / b = 1)
      simpa using hm
    refine ⟨(a / b) • v, hc, ?_⟩
    calc
      b • ((a / b) • v) = a • v := by
        have hs : b * (a / b) = a := by field_simp [hb]
        rw [smul_smul]
        rw [hs]
      _ = x := hxeq



/-!
## Voronoi cell of the mapped submodule

The inequalities defining `voronoiImage A ℒ` range over vectors `A z` with `z ∈ ℒ`.
The Voronoi cell of `ℒ.map (A.restrictScalars ℤ)` ranges over the same vectors.
-/

/-- The Voronoi cell of the mapped submodule equals `voronoiImage A ℒ`. -/
lemma voronoi_map_lattice (A : E →ₗ[ℝ] E) (ℒ : Submodule ℤ E) :
    VC (ℒ.map (A.restrictScalars ℤ)) = voronoiImage A ℒ := by
  ext x
  rw [Submission.Voronoi.mem_voronoi]
  rw [mem_voronoiImage]
  constructor
  · intro hx z
    have hw : (A.restrictScalars ℤ) (z : E) ∈ ℒ.map (A.restrictScalars ℤ) := by
      rw [Submodule.mem_map]
      refine ⟨(z : E), z.2, rfl⟩
    have h := hx ⟨(A.restrictScalars ℤ) (z : E), hw⟩
    simpa using h
  · intro hx w
    have hw2 : (w : E) ∈ ℒ.map (A.restrictScalars ℤ) := w.2
    rw [Submodule.mem_map] at hw2
    rcases hw2 with ⟨y, hy, hyw⟩
    have h := hx ⟨y, hy⟩
    have hval : (w : E) = A y := by
      simpa using hyw.symm
    rw [hval]
    exact h



/-!
## Volume scaling under linear maps

The additive Haar measure formula gives `volume (A '' V) = |det A| · volume V`
in extended nonnegative reals for any real-linear endomorphism `A`. The module
also gives the corresponding real-volume formula for positive scalar dilations.
-/

/-- measure scaling under a linear map: `λ(A·V) = |det A|·λ(V)` (any `V`, any `A`). -/
theorem measure_map_cell (A : E →ₗ[ℝ] E) (V : Set E) :
    (volume : Measure E) (A '' V) = ENNReal.ofReal |LinearMap.det A| * (volume : Measure E) V := by
  exact addHaar_image_linearMap (μ := (volume : Measure E)) (f := A) V









theorem measure_smul (c : ℝ) (V : Set E) :
    (volume : Measure E) (c • V) = ENNReal.ofReal |c ^ Module.finrank ℝ E| * (volume : Measure E) V := by
  have h := addHaar_image_linearMap (μ := (volume : Measure E))
    (f := (c • LinearMap.id : E →ₗ[ℝ] E)) V
  have hdet : LinearMap.det ((c • LinearMap.id) : E →ₗ[ℝ] E) = c ^ Module.finrank ℝ E := by
    rw [LinearMap.det_smul, LinearMap.det_id]
    simp
  have him : ((c • LinearMap.id : E →ₗ[ℝ] E) '' V) = c • V := by
    ext x
    simp [Set.mem_smul_set]
  rw [hdet] at h
  rwa [him] at h


theorem measureReal_smul (c : ℝ) (hc : 0 ≤ c) (V : Set E) :
    (volume : Measure E).real (c • V) = c ^ Module.finrank ℝ E * (volume : Measure E).real V := by
  have htr := congrArg ENNReal.toReal (measure_smul c V)
  have hR : ((volume : Measure E) (c • V)).toReal = (volume : Measure E).real (c • V) := rfl
  have hdet0 : 0 ≤ c ^ Module.finrank ℝ E := pow_nonneg hc _
  have hL : (ENNReal.ofReal |c ^ Module.finrank ℝ E| * (volume : Measure E) V).toReal =
      c ^ Module.finrank ℝ E * (volume : Measure E).real V := by
    rw [ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal]
    · congr 1
      exact abs_of_nonneg hdet0
    · exact abs_nonneg _
  rwa [hR, hL] at htr














/-!
## Volume of a shell between scalar dilations

For a measurable convex set `V` of finite volume containing `0` and `0 ≤ a < 1`,
the two scaled sets `(1-a) • V` and `(1+a) • V` are nested. Subtracting their volumes
gives `((1+a)^n - (1-a)^n) · volume.real V` for the shell, where `n` is the ambient
dimension. This yields the upper bound in `measureReal_shell_le`.
-/

/-- linear equiv for scalar multiplication by nonzero c -/
noncomputable def smulLinEquiv (c : ℝ) (hc : c ≠ 0) : E ≃ₗ[ℝ] E where
  toFun := fun x => c • x
  invFun := fun x => c⁻¹ • x
  map_add' := by intro x y; simp [smul_add]
  map_smul' := by intro a x; simp [smul_smul, mul_comm]
  left_inv := by
    intro x
    dsimp
    rw [smul_smul]
    field_simp [hc]
    simp
  right_inv := by
    intro x
    dsimp
    rw [smul_smul]
    field_simp [hc]
    simp

lemma smul_measurableSet_of_measurableSet {c : ℝ} (hc : c ≠ 0) {V : Set E}
    (hV : MeasurableSet V) : MeasurableSet (c • V) := by
  let L : E ≃ₗ[ℝ] E := smulLinEquiv c hc
  let e : E ≃ᵐ E := L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hfun : ∀ x : E, e x = c • x := by
    intro x
    rfl
  have himg : e '' V = c • V := by
    ext y
    constructor
    · intro hy
      rcases hy with ⟨x, hx, hxy⟩
      rw [← hxy]
      rw [hfun]
      exact Set.mem_smul_set.mpr ⟨x, hx, rfl⟩
    · intro hy
      rcases (Set.mem_smul_set.mp hy) with ⟨x, hx, hxy⟩
      refine ⟨x, hx, ?_⟩
      rw [hfun]
      exact hxy
  rw [← himg]
  exact (MeasurableEquiv.measurableSet_image e).mpr hV

/-- real-measure difference bound for a scalar shell `(1+a)V ∖ (1−a)V`, `0 ≤ a < 1`. -/
lemma measureReal_shell_le (a : ℝ) (V : Set E) (hC : Convex ℝ V) (h0 : (0 : E) ∈ V)
    (hVmeas : MeasurableSet V) (hVfin : (volume : Measure E) V ≠ ⊤) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (volume : Measure E).real (((1 + a) • V) \ ((1 - a) • V)) ≤
      (((1 + a) ^ (Module.finrank ℝ E)) - ((1 - a) ^ (Module.finrank ℝ E))) *
        (volume : Measure E).real V := by
  let s : Set E := (1 + a) • V
  let t : Set E := (1 - a) • V
  have hc1 : 0 ≤ 1 + a := by linarith
  have hc2pos : 0 < 1 - a := by linarith
  have hc2ne : 1 - a ≠ 0 := ne_of_gt hc2pos
  have hc20 : 0 ≤ 1 - a := le_of_lt hc2pos
  have hc21 : 1 - a ≤ 1 + a := by linarith
  have hsub : t ⊆ s := by
    dsimp [s, t]
    exact smul_subset_smul_of_le (V := V) hC h0 hc20 hc21
  have hst : s ∩ t = t := by
    ext x
    constructor
    · intro hx; exact hx.2
    · intro hx; exact ⟨hsub hx, hx⟩
  have htNull : NullMeasurableSet t (volume : Measure E) := by
    dsimp [t]
    exact (smul_measurableSet_of_measurableSet hc2ne hVmeas).nullMeasurableSet
  have hms := measure_smul (1 + a) V
  have hfin_s : (volume : Measure E) s ≠ ⊤ := by
    dsimp [s]
    rw [hms]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin
  have hadd := measureReal_inter_add_sdiff₀ (μ := (volume : Measure E)) (s := s) (t := t) htNull
    (h := hfin_s)
  have hsr : (volume : Measure E).real s = (volume : Measure E).real t +
      (volume : Measure E).real (s \ t) := by
    rw [hst] at hadd
    simpa [add_comm, add_left_comm, add_assoc] using hadd.symm
  have hs : (volume : Measure E).real s =
      (1 + a) ^ (Module.finrank ℝ E) * (volume : Measure E).real V := by
    dsimp [s]
    exact measureReal_smul (1 + a) hc1 V
  have ht : (volume : Measure E).real t =
      (1 - a) ^ (Module.finrank ℝ E) * (volume : Measure E).real V := by
    dsimp [t]
    exact measureReal_smul (1 - a) hc20 V
  have hdiff : (volume : Measure E).real (s \ t) =
      (((1 + a) ^ (Module.finrank ℝ E)) - ((1 - a) ^ (Module.finrank ℝ E))) *
        (volume : Measure E).real V := by
    have hsub2 : (volume : Measure E).real s - (volume : Measure E).real t =
        (volume : Measure E).real (s \ t) := by linarith
    rw [← hsub2]
    rw [hs, ht]
    ring
  rw [hdiff]

/-- Let the Voronoi cell `V` contain `closedBall 0 r` and lie in `closedBall 0 R`, with
`r > 0` and `R ≥ 0`. Suppose `ε ≥ 0` and `‖A w − w‖ ≤ ε ‖w‖` for every `w`.
Then `A '' V ⊆ (1 + νε) • V`, where `ν = 4 + 4R/r`. -/
lemma image_cell_upper_shell (r R ε : ℝ) (hr : 0 < r) (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε)
    {ℒ : Submodule ℤ E} (hball : Metric.closedBall (0 : E) r ⊆ VC ℒ)
    (hcell : VC ℒ ⊆ Metric.closedBall (0 : E) R)
    (A : E →ₗ[ℝ] E) (hA : ∀ w : E, ‖A w - w‖ ≤ ε * ‖w‖) :
    A '' VC ℒ ⊆ (1 + (4 + 4 * (R / r)) * ε) • VC ℒ := by
  have hsub := image_cell_subset_scale (ℒ := ℒ) r R hr hR0 hball hcell A ε hε0 hA
  have hq0 : 0 ≤ R / r := div_nonneg hR0 (le_of_lt hr)
  have hRr : ε * R / r = ε * (R / r) := by
    field_simp [ne_of_gt hr]
  have hle0 : R / r ≤ 4 + 4 * (R / r) := by nlinarith
  have hle : ε * (R / r) ≤ (4 + 4 * (R / r)) * ε := by
    have hm := mul_le_mul_of_nonneg_left hle0 hε0
    -- hm : ε*(R/r) ≤ ε*(4 + 4*(R/r)); goal commuted
    nlinarith [hm]
  have hfac : 1 + ε * R / r ≤ 1 + (4 + 4 * (R / r)) * ε := by
    nlinarith [hRr, hle]
  have hc10 : 0 ≤ 1 + ε * R / r := by
    have hpos : 0 ≤ ε * (R / r) := mul_nonneg hε0 hq0
    nlinarith [hRr, hpos]
  have hVc : Convex ℝ (VC ℒ) := Submission.Voronoi.voronoi_convex ℒ
  have hV0 : (0 : E) ∈ VC ℒ := zero_mem_voronoi ℒ
  exact hsub.trans (smul_subset_smul_of_le hVc hV0 hc10 hfac)

/-- If `νε ≤ 1`, the dilate `(1-νε) • V` lies in the Voronoi cell of the mapped
submodule under the stated perturbation and radius bounds, where `ν = 4 + 4R/r`. -/
lemma voronoiImage_left_shell (r R ε : ℝ) (hr : 0 < r) (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) (hνe : (4 + 4 * (R / r)) * ε ≤ 1)
    {ℒ : Submodule ℤ E} {A : E →ₗ[ℝ] E}
    (hlam : ∀ z : ℒ, z ≠ 0 → r ≤ ‖(z : E)‖)
    (hA : ∀ w : E, ‖A w - w‖ ≤ ε * ‖w‖)
    (hcell : VC ℒ ⊆ Metric.closedBall (0 : E) R) :
    (1 - (4 + 4 * (R / r)) * ε) • VC ℒ ⊆ voronoiImage A ℒ := by
  let ν : ℝ := 4 + 4 * (R / r)
  have hleft_s : (1 - ν * ε) ≤ (1 - ε) ^ 2 / (1 + 2 * ε * R / r) := by
    dsimp [ν]
    exact scale_left_ge r R ε hr hR0 hε0
  have hleft0 : 0 ≤ 1 - ν * ε := by
    dsimp [ν]
    exact sub_nonneg.mpr hνe
  have hVc : Convex ℝ (VC ℒ) := Submission.Voronoi.voronoi_convex ℒ
  have hV0 : (0 : E) ∈ VC ℒ := zero_mem_voronoi ℒ
  have hinc1 : (1 - ν * ε) • VC ℒ ⊆ ((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) • VC ℒ := by
    exact smul_subset_smul_of_le hVc hV0 hleft0 hleft_s
  have hinc2 : ((1 - ε) ^ 2 / (1 + 2 * ε * R / r)) • VC ℒ ⊆ voronoiImage A ℒ := by
    exact scaled_cell_subset_voronoiImage r R ε hr hR0 hε1 hε0 hlam hA hcell
  exact hinc1.trans hinc2

/-- **Shell linearization**: for `0 ≤ x ≤ 1`, `(1+x)^m − (1−x)^m ≤ m·2^m·x`.  (Companion of
`measureReal_shell_le`: turns the exact shell difference into an `O(ε)` bound.) -/
lemma shell_pow_lin (m : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) ^ m - (1 - x) ^ m ≤ (m : ℝ) * (2 : ℝ) ^ m * x := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h1x0 : 0 ≤ 1 + x := by linarith
      have h1mx0 : 0 ≤ 1 - x := by linarith
      have h1mx1 : 1 - x ≤ 1 := by linarith
      have h2x0 : 0 ≤ 2 * x := by nlinarith
      have hpow1 : (1 - x) ^ m ≤ 1 := by
        have h := pow_le_pow_left₀ h1mx0 h1mx1 m
        simpa using h
      have hF : (1 + x) ^ m * (1 + x) - (1 - x) ^ m * (1 - x) =
          ((1 + x) ^ m - (1 - x) ^ m) * (1 + x) + (1 - x) ^ m * (2 * x) := by
        ring
      have hterm1 : ((1 + x) ^ m - (1 - x) ^ m) * (1 + x) ≤
          ((m : ℝ) * (2 : ℝ) ^ m * x) * (1 + x) :=
        mul_le_mul_of_nonneg_right ih h1x0
      have hterm2 : (1 - x) ^ m * (2 * x) ≤ 2 * x := by
        exact (mul_le_mul_of_nonneg_right hpow1 h2x0).trans_eq (by ring)
      have hcomb : ((1 + x) ^ m - (1 - x) ^ m) * (1 + x) + (1 - x) ^ m * (2 * x) ≤
          ((m : ℝ) * (2 : ℝ) ^ m * x) * (1 + x) + 2 * x :=
        add_le_add hterm1 hterm2
      have hih0 : 0 ≤ (m : ℝ) * (2 : ℝ) ^ m * x := by
        exact mul_nonneg (mul_nonneg (by positivity : 0 ≤ (m : ℝ)) (pow_nonneg (by norm_num) m)) hx0
      have hb1 : ((m : ℝ) * (2 : ℝ) ^ m * x) * (1 + x) ≤ (m : ℝ) * (2 : ℝ) ^ m * x * 2 := by
        have h1x : 1 + x ≤ 2 := by linarith
        nlinarith [hih0, h1x]
      have hpm : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ)) (Nat.zero_le m)
        simpa using h
      have hmul2 := mul_le_mul_of_nonneg_right hpm h2x0
      have hmcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_num
      calc
        (1 + x) ^ (m + 1) - (1 - x) ^ (m + 1)
            ≤ ((m : ℝ) * (2 : ℝ) ^ m * x) * (1 + x) + 2 * x := by
              simp only [pow_succ]
              rw [hF]
              exact hcomb
        _ ≤ (m : ℝ) * (2 : ℝ) ^ m * x * 2 + 2 * x := by
              nlinarith [hb1]
        _ ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) * x := by
              rw [hmcast]
              simp only [pow_succ']
              nlinarith [hmul2]
end Submission.EpsVoronoi
