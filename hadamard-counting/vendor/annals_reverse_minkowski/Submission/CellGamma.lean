-- Documentation revised and duplicate namespace openings removed for the Hadamard counting supplement.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.CellContinuity
public import Submission.Boundary

@[expose] public section

open Module Real MeasureTheory Filter
open scoped Real BigOperators InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Continuity of Voronoi-cell Gaussian mass

For `s > 0`, the Gaussian masses of the Voronoi cells for matrices
`Aₙ` converge to the mass for `A₀` whenever `Aₙ → A₀` entrywise and `A₀`
is nonsingular.

Off the null tie set of the limit lattice, cell membership is eventually
constant. The indicators of the cells multiplied by the Gaussian density
converge almost everywhere. The integrable Gaussian bounds these products,
so dominated convergence gives convergence of the masses.
-/

noncomputable section
namespace Submission.CellGamma

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "VC" => Submission.Voronoi.voronoi

open Submission.CellContinuity
open Submission.StableCompact
open Submission.LatticeParam

theorem gammaMass_tendsto_of_matrix_tendsto (s : ℝ) (hs : 0 < s)
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (hdet₀ : A₀.det ≠ 0)
    (An : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hconv : Filter.Tendsto An Filter.atTop (𝓝 A₀)) :
    Filter.Tendsto (fun n : ℕ =>
        Submission.GaussianMeasure.gammaMass s (VC (latticeOfMatrix (An n))))
      Filter.atTop
      (𝓝 (Submission.GaussianMeasure.gammaMass s (VC (latticeOfMatrix A₀)))) := by
  classical
  have hu : 0 < 1 / s := one_div_pos.mpr hs
  let g : E → ℝ := fun z => Submission.Cvp.gaussianF (1 / s) z
  let F : ℕ → E → ℝ := fun n => (VC (latticeOfMatrix (An n))).indicator g
  let f : E → ℝ := (VC (latticeOfMatrix A₀)).indicator g
  have hgpos : ∀ x : E, 0 ≤ g x := by
    intro x
    exact Submission.Cvp.gaussianF_nonneg (1 / s) (le_of_lt hu) x
  have hgcont : Continuous g := by
    dsimp [g, Submission.Cvp.gaussianF]
    fun_prop
  have hgmeas : Measurable g := hgcont.measurable
  have hg_int : Integrable g := by
    simpa [g] using (Submission.Cvp.gaussianF_integrable (1 / s) hu)
  have hVmeas (A : Matrix (Fin m) (Fin m) ℝ) : MeasurableSet (VC (latticeOfMatrix A)) :=
    Submission.Voronoi.voronoi_measurable (latticeOfMatrix A)
  -- γ s (V A) = ∫ (V A).indicator g
  have hγ_int (A : Matrix (Fin m) (Fin m) ℝ) :
      Submission.GaussianMeasure.gammaMass s (VC (latticeOfMatrix A)) =
        ∫ x : E, (VC (latticeOfMatrix A)).indicator g x := by
    have hb : Submission.GaussianMeasure.gammaMass s (VC (latticeOfMatrix A)) =
        ∫ x in (VC (latticeOfMatrix A)), g x := by
      simpa [g] using (Submission.Boundary.gammaMass_eq_gaussianF_integral (m := m) s hs
        (VC (latticeOfMatrix A)))
    calc
      Submission.GaussianMeasure.gammaMass s (VC (latticeOfMatrix A)) =
          ∫ x in (VC (latticeOfMatrix A)), g x := hb
      _ = ∫ x : E, (VC (latticeOfMatrix A)).indicator g x := by
        exact (MeasureTheory.integral_indicator (hVmeas A)).symm
  -- measurability of the integrands
  have hFmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) := by
    intro n
    dsimp [F]
    exact (Measurable.indicator hgmeas (hVmeas (An n))).aestronglyMeasurable
  -- domination: |F n z| ≤ g z pointwise
  have hbound_pt (n : ℕ) (z : E) : ‖F n z‖ ≤ g z := by
    dsimp [F]
    by_cases hz : z ∈ VC (latticeOfMatrix (An n))
    · have h1 : (VC (latticeOfMatrix (An n))).indicator g z = g z := by simp [Set.indicator, hz]
      rw [h1]
      rw [abs_of_nonneg (hgpos z)]
    · have h1 : (VC (latticeOfMatrix (An n))).indicator g z = 0 := by simp [Set.indicator, hz]
      rw [h1]
      simpa using hgpos z
  have h_bound : ∀ n : ℕ, ∀ᵐ z ∂(volume : Measure E), ‖F n z‖ ≤ g z := fun n =>
    Filter.Eventually.of_forall (hbound_pt n)
  -- pointwise convergence off the tie set
  have hpt (z : E) (hz : z ∉ Submission.VoronoiContinuity.tieSet (latticeOfMatrix A₀)) :
      Filter.Tendsto (fun n : ℕ => F n z) Filter.atTop (𝓝 (f z)) := by
    have hev : ∀ᶠ n in Filter.atTop,
        (z ∈ VC (latticeOfMatrix (An n)) ↔ z ∈ VC (latticeOfMatrix A₀)) :=
      cell_mem_eventual A₀ hdet₀ z hz An hconv
    have hconst : (fun n : ℕ => F n z) =ᶠ[Filter.atTop] fun _ : ℕ => f z := by
      refine hev.mono ?_
      intro n hn
      by_cases hz0 : z ∈ VC (latticeOfMatrix A₀)
      · have hzn : z ∈ VC (latticeOfMatrix (An n)) := hn.mpr hz0
        dsimp [F, f]
        simp [Set.indicator, hz0, hzn]
      · have hzn : z ∉ VC (latticeOfMatrix (An n)) := fun hzV => hz0 (hn.mp hzV)
        dsimp [F, f]
        simp [Set.indicator, hz0, hzn]
    exact Filter.Tendsto.congr' hconst.symm (tendsto_const_nhds (x := f z))
  have hlim_ae : ∀ᵐ z ∂(volume : Measure E),
      Filter.Tendsto (fun n : ℕ => F n z) Filter.atTop (𝓝 (f z)) := by
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.Measure.mono_null ?_ (volume_tieSet_zero_of_matrix A₀)
    intro z hz
    by_contra hzt
    exact hz (hpt z hzt)
  -- dominated convergence
  have hD : Filter.Tendsto (fun n : ℕ => ∫ x : E, F n x) Filter.atTop
      (𝓝 (∫ x : E, f x)) := by
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (μ := (volume : Measure E))
      (F := F) (f := f) (bound := g) hFmeas hg_int h_bound hlim_ae
  have hfun_eq : (fun n : ℕ =>
        Submission.GaussianMeasure.gammaMass s (VC (latticeOfMatrix (An n)))) =
      fun n : ℕ => ∫ x : E, F n x := by
    funext n
    simpa [F] using hγ_int (An n)
  have hfγ : Submission.GaussianMeasure.gammaMass s (VC (latticeOfMatrix A₀)) = ∫ x : E, f x := by
    simpa [f] using hγ_int A₀
  rw [hfun_eq, hfγ]
  exact hD
