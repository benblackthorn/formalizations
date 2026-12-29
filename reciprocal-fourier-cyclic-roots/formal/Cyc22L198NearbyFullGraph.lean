module

public import Cyc22L198NearbyImplicit
import Cyc22L198NearbyNeighbourhood
import Mathlib.Topology.Constructions

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial Filter
open scoped Topology
noncomputable section

/-- The unique nearby branch of the **full saturated graph** in its
    actual total chart. Projection to the primal chart is still separate. -/
theorem nearby_saturated_graph {h : Weight} {i : G} {m : Mark} {z : Pair}
    (point : atBoundary h i m z) (one : localUnitLength h i m z) :
    let p : Option Slot → ℂ := fun j => evaluateAt z (.some j)
    ∃ (s b : Option Slot → Ambient) (ψ : ℂ → (Option Slot → ℂ)),
      (∀ j, eval (evaluateAt z) (s j) ≠ 0) ∧
      (∀ j, s j * (X (.some j) - C (p j)) - epsVar * b j ∈ graphClosure h i m) ∧
      ψ 0 = p ∧ Tendsto ψ (𝓝 0) (𝓝 p) ∧
      (∀ᶠ t in 𝓝 0, ∀ f ∈ graphClosure h i m, eval (splitPoint t (ψ t)) f = 0) ∧
      ∀ᶠ v : ℂ × (Option Slot → ℂ) in 𝓝 ((0 : ℂ), p),
        (∀ f ∈ graphClosure h i m, eval (splitPoint v.1 v.2) f = 0) ↔ ψ v.1 = v.2 := by
  let p : Option Slot → ℂ := fun j => evaluateAt z (.some j)
  let x : ℂ × (Option Slot → ℂ) := (0, p)
  let lift (v : ℂ × (Option Slot → ℂ)) := splitPoint v.1 v.2
  obtain ⟨s, b, hs, hi, open_rows⟩ := nearby_graph_rows point one
  obtain ⟨ψ, ψ0, converges, solves, unique⟩ := chosen_rows_implicit z s b hs
  have at_x : lift x = evaluateAt z := by
    funext j
    cases j <;> rfl
  have lift_cont : Continuous lift := by
    apply continuous_pi
    intro j
    cases j with
    | none => exact continuous_fst
    | some j => exact (continuous_apply j).comp continuous_snd
  have lift_lim : Tendsto lift (𝓝 x) (𝓝 (evaluateAt z)) := by
    rw [← at_x]
    exact lift_cont.continuousAt
  have same := lift_lim.eventually open_rows
  refine ⟨s, b, ψ, hs, hi, ψ0, converges, ?_, ?_⟩
  · have into : Tendsto (fun t : ℂ => (t, ψ t)) (𝓝 0) (𝓝 x) :=
      tendsto_id.prodMk_nhds converges
    exact ((into.eventually same).and solves).mono fun t ⟨full, w⟩ =>
      full.mpr (fun j => congrFun w j)
  exact (same.and unique).mono fun v ⟨full, u⟩ => full.trans
    ((show (∀ j, eval (lift v)
        (s j * (X (.some j) - C (p j)) - epsVar * b j) = 0) ↔
        (fun j => eval (lift v)
          (s j * (X (.some j) - C (p j)) - epsVar * b j)) = 0 from
      ⟨fun w => funext w, fun w j => congrFun w j⟩).trans u)

end
end RF.CyclicRootRoles.At22.Nearby
