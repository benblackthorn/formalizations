module

public import BHWholeGermLocal
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Shrink both neighbourhoods so that the family and the recovery map
restrict to mutually inverse analytic coordinates on the solution set. -/

public section

namespace BHWholeGerm

open Filter
open BHPrintedPair.P8 (base)
open scoped Topology

/-- Every family with analytic recovery gives an immersed analytic chart
of the entire labelled germ once the dephased tangent has dimension four. -/
theorem answer : claim := by
  intro count F R h
  have r := h.2.2.1.continuousAt.tendsto
  rw [h.origin] at r
  have f := h.2.1.continuousAt.tendsto
  rw [h.1] at f
  have good : ∀ᶠ x in 𝓝 0, AnalyticAt ℝ F x ∧ AnalyticAt ℝ R (F x) ∧
      Solution (F x) ∧ R (F x) = x :=
    h.2.1.eventually_analyticAt.and ((f.eventually h.2.2.1.eventually_analyticAt).and
      (h.2.2.2.1.and h.2.2.2.2))
  obtain ⟨W, hw, wo, wz⟩ := mem_nhds_iff.mp good
  have near : ∀ᶠ y in 𝓝 (show Seed from base),
      AnalyticAt ℝ R y ∧ R y ∈ W ∧ (Solution y → F (R y) = y) :=
    h.2.2.1.eventually_analyticAt.and
      ((r.eventually (wo.eventually_mem wz)).and (h.recover count))
  obtain ⟨V, hv, vo, vb⟩ := mem_nhds_iff.mp near
  let U := W ∩ F ⁻¹' V
  have uo : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (wo.mem_nhds hx.1) ((hw hx.1).1.continuousAt (vo.mem_nhds hx.2))
  refine ⟨h.1, h.origin, U, V, uo, vo, ⟨wz, ?_⟩, vb, fun _ hx => (hw hx.1).1,
    fun _ hy => (hv hy).1, ?_, ?_, fun _ hx => (hw hx.1).2.2.2, ?_⟩
  · change F 0 ∈ V
    rw [h.1]
    exact vb
  · intro x hx
    have inv : ∀ᶠ y in 𝓝 x, R (F y) = y :=
      (wo.eventually_mem hx.1).mono fun _ hy => (hw hy).2.2.2
    exact (left_derivative (hw hx.1).1 (hw hx.1).2.1 inv).injective
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hx.2, (hw hx.1).2.2.1⟩
    · intro y hy
      have eq := (hv hy.1).2.2 hy.2
      exact ⟨R y, ⟨(hv hy.1).2.1, Set.mem_preimage.mpr (eq.symm ▸ hy.1)⟩, eq⟩
  · intro y hy sy
    have eq := (hv hy).2.2 sy
    exact ⟨⟨(hv hy).2.1, Set.mem_preimage.mpr (eq.symm ▸ hy)⟩, eq⟩

/-- A certified set of four linear coordinates on the dephased tangent
supplies exactly the dimension premise. -/
theorem tangent_count_of_coordinates
    (e : ↥(Submodule.span ℝ (BHPrintedPair.P8.atFirst Complex.ofRealHom base 0))
      ≃ₗ[ℝ] Point) : tangentCount := by
  unfold tangentCount
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Existential form for composing the chart construction with the tangent calculation. -/
theorem of_family (count : tangentCount) (family : ∃ F R, Family F R) :
    ∃ F R, Whole F R := by
  obtain ⟨F, R, h⟩ := family
  exact ⟨F, R, answer count F R h⟩

end BHWholeGerm
