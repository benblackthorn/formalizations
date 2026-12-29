module

public import Cyc22L198NearbyFullGraph
import Cyc22L198NearbyProjectedUnique
import Cyc22L198NearbyOriginalChartOpen
import Cyc22L198CovectorRows
import Cyc22L198MaskWave
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Separation.Basic

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial Filter
open scoped Topology
noncomputable section
attribute [local irreducible] labels

/-- Each actual simple boundary chart supplies a nearby branch in one
    fixed primal ball, with the precise graph witnesses retained for
    the separate unreduced local-algebra comparison. -/
theorem nearby_chart_in_fixed_ball
    {h : Weight} {i : G} {m : Mark} {z : Pair} {r : Mask}
    (hr : r ∈ labels) (point : atBoundary h i m z) (read : reads z r)
    (one : localUnitLength h i m z) (charge : charged h) :
    let p : Option Slot → ℂ := fun j => evaluateAt z (.some j)
    ∃ (s b : Option Slot → Ambient) (ψ : ℂ → (Option Slot → ℂ)) (ρ : ℝ),
      let x : ℂ → Vec := fun t j => ψ t (.some (.inl j))
      (∀ j, eval (evaluateAt z) (s j) ≠ 0) ∧
      (∀ j, s j * (X (.some j) - C (p j)) - epsVar * b j ∈ graphClosure h i m) ∧
      ψ 0 = p ∧ Tendsto ψ (𝓝 0) (𝓝 p) ∧
      0 < ρ ∧ x 0 = z.1 ∧ Tendsto x (𝓝 0) (𝓝 z.1) ∧
      ∀ᶠ t in 𝓝 0, t ≠ 0 →
        (∀ f ∈ graphClosure h i m, eval (splitPoint t (ψ t)) f = 0) ∧
        ψ t none ≠ 0 ∧ (∀ j, perturb h t j ≠ 0) ∧
        x t i = 1 ∧ x t ∈ Metric.ball z.1 ρ ∧ (∀ j, form j (x t) ≠ 0) ∧
        dependence (fun j => perturb h t j / form j (x t)) ∧
        (∀ v ∈ Metric.ball z.1 ρ, v i = 1 → (∀ j, form j v ≠ 0) →
          dependence (fun j => perturb h t j / form j v) → v = x t) ∧
        x t 0 ≠ 0 := by
  obtain ⟨s, b, ψ, hs, hi, ψ0, lim, sat, full_unique⟩ := nearby_saturated_graph point one
  let x (t : ℂ) (j : G) := ψ t (.some (.inl j))
  have x0 : x 0 = z.1 := by
    funext j
    exact congrFun ψ0 (.some (.inl j))
  have xlim : Tendsto x (𝓝 0) (𝓝 z.1) :=
    tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mp lim (.some (.inl j)))
  have proj_unique := eventually_projected_unique hr point read ψ
    (full_unique.mono fun _ hu => hu.mp)
  let U : Set (ℂ × Vec) := {v | v.1 ≠ 0 → perturb h v.1 m ≠ 0 →
    v.2 i = 1 → (∀ j, form j v.2 ≠ 0) →
    dependence (fun j => perturb h v.1 j / form j v.2) → v.2 = x v.1}
  have open_U : U ∈ 𝓝 ((0 : ℂ), z.1) := proj_unique
  obtain ⟨ρ, ρ0, within⟩ := Metric.mem_nhds_iff.mp open_U
  have small : ∀ᶠ t : ℂ in 𝓝 0, t ∈ Metric.ball 0 ρ := Metric.ball_mem_nhds 0 ρ0
  have close : ∀ᶠ t in 𝓝 0, x t ∈ Metric.ball z.1 ρ :=
    xlim.eventually (Metric.ball_mem_nhds _ ρ0)
  have weights : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, perturb h t j ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro j
    have cont : ContinuousAt (fun t : ℂ => perturb h t j) 0 := by
      unfold perturb
      fun_prop
    apply cont.eventually_ne
    cases j <;> simp [perturb, central]
  have heavy : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, selected r j → ψ t (.some (.inr j)) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : selected r j
    · have tlim := tendsto_pi_nhds.mp lim (.some (.inr j))
      have nz : z.2 j ≠ 0 := (read.2 j).mpr hj
      exact (tlim.eventually_ne nz).mono (fun _ out _ => out)
    exact Eventually.of_forall (fun _ h => (hj h).elim)
  refine ⟨s, b, ψ, ρ, hs, hi, ψ0, lim, ρ0, x0, xlim, ?_⟩
  refine (sat.and (weights.and (heavy.and (small.and close)))).mono
    fun t ⟨graphs, ww, c, time, xb⟩ tn => ?_
  let y := splitPoint t (ψ t)
  have g : y (.some none) ≠ 0 :=
    charged_graph_product_ne hr point read charge y graphs tn c
  have zero : ∀ f ∈ graphIdeal h i m, eval y f = 0 :=
    fun f hf => graphs f (Overlap.in_closure hf)
  obtain ⟨xi, live, dep⟩ := raw_chart_stationary h i m y zero g ww
  refine ⟨graphs, g, ww, xi, xb, live, dep, ?_, ?_⟩
  · intro v hv vi fv dv
    have both : (t, v) ∈ Metric.ball ((0 : ℂ), z.1) ρ := by
      rw [← ball_prod_same]
      exact ⟨time, hv⟩
    exact within both tn (ww m) vi fv dv
  exact fun e => live (.inl 0) ((Literal.time_form 0 (x t)).trans e)

end
end RF.CyclicRootRoles.At22.Nearby
