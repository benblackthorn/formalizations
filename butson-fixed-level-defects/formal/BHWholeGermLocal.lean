module

public import BHWholeGermTangent
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Finiteness.Prod

/-! The family fills the kernel. Adjoining the recovery coordinates to the
polynomial constraints therefore gives a locally injective ambient map. -/

public section

noncomputable section
namespace BHWholeGerm

open Filter
open BHPrintedPair.P8 (base)
open scoped Topology

variable {F : Point → Seed} {R : Seed → Point}

/-- Wherever the recovery is a local left inverse, so is its derivative. -/
theorem left_derivative {x : Point} (hf : AnalyticAt ℝ F x) (hr : AnalyticAt ℝ R (F x))
    (inv : ∀ᶠ y in 𝓝 x, R (F y) = y) :
    Function.LeftInverse (fderiv ℝ R (F x)) (fderiv ℝ F x) := by
  have he : R ∘ F =ᶠ[𝓝 x] id := inv
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hr.differentiableAt hf.differentiableAt, fderiv_id] at hd
  exact fun v => DFunLike.congr_fun hd v

/-- The recovery maps the seed back to the parameter origin. -/
theorem Family.origin (h : Family F R) : R base = 0 := by
  rw [← h.1]
  exact h.2.2.2.2.self_of_nhds

private theorem Family.at_base (h : Family F R) : Solution base := by
  rw [← h.1]
  exact h.2.2.2.1.self_of_nhds

private theorem Family.left (h : Family F R) :
    Function.LeftInverse (fderiv ℝ R base) (fderiv ℝ F 0) := by
  rw [← h.1]
  exact left_derivative h.2.1 (by rw [h.1]; exact h.2.2.1) h.2.2.2.2

/-- The family derivative accounts for every solution of the linearization. -/
theorem Family.full_kernel (h : Family F R) (count : tangentCount) :
    LinearMap.range (fderiv ℝ F 0).toLinearMap = kernel := by
  have he : equations ∘ F =ᶠ[𝓝 0] Function.const Point (equations base) :=
    h.2.2.2.1.mono fun _ hy => equations_equal hy h.at_base
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp 0 (analytic_equations (F 0)).differentiableAt h.2.1.differentiableAt,
    fderiv_const, h.1] at hd
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hd v
  · have inj : Function.Injective (fderiv ℝ F 0).toLinearMap := h.left.injective
    rw [LinearMap.finrank_range_of_inj inj, Module.finrank_pi, Fintype.card_fin]
    exact kernel_bound count h.at_base

private theorem augmented (h : Family F R) (count : tangentCount) :
    Function.Injective (fderiv ℝ (fun y => (R y, equations y)) base) := by
  rw [h.2.2.1.differentiableAt.fderiv_prodMk (analytic_equations base).differentiableAt]
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have hr : fderiv ℝ R base y = 0 := congrArg Prod.fst hy
  have hk : y ∈ kernel := congrArg Prod.snd hy
  rw [← h.full_kernel count] at hk
  obtain ⟨x, rfl⟩ := hk
  have zero : x = 0 := (h.left x).symm.trans hr
  rw [zero, map_zero]

private theorem local_inverse {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {A : Seed → G} (ha : AnalyticAt ℝ A base)
    (hi : Function.Injective (fderiv ℝ A base)) :
    ∃ B : G → Seed, ∀ᶠ y in 𝓝 (show Seed from base), B (A y) = y := by
  obtain ⟨L, hl⟩ := (fderiv ℝ A base).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P := L.toContinuousLinearMap
  let E := ContinuousLinearEquiv.refl ℝ Seed
  have eq : P.comp (fderiv ℝ A base) = (E : Seed →L[ℝ] Seed) := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hl v
  have h := P.hasStrictFDerivAt.comp base ha.hasStrictFDerivAt
  erw [eq] at h
  exact ⟨fun y => h.localInverse _ E base (P y), h.eventually_left_inverse⟩

/-- The recovery identity holds for all nearby solutions of the original equations. -/
theorem Family.recover (h : Family F R) (count : tangentCount) :
    ∀ᶠ y in 𝓝 (show Seed from base), Solution y → F (R y) = y := by
  obtain ⟨B, hb⟩ := local_inverse (h.2.2.1.prod (analytic_equations base)) (augmented h count)
  have r := h.2.2.1.continuousAt.tendsto
  rw [h.origin] at r
  have f := h.2.1.continuousAt.tendsto
  rw [h.1] at f
  filter_upwards [hb, r.eventually (f.eventually hb), r.eventually h.2.2.2.1,
    r.eventually h.2.2.2.2] with y hy hfy sol inv
  intro sy
  exact hfy.symm.trans ((congrArg B (Prod.ext inv (equations_equal sol sy))).trans hy)

end BHWholeGerm
end
