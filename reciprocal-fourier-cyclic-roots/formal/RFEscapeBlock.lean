module

public import RFEscapeRows
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ModularLattice

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem cut {R K : Finset I} (h : Disjoint (rows L K) (rows L (R \ K))) :
    IsBlock L R K := by
  obtain ⟨H, hH, hc⟩ := h.symm.exists_isCompl
  refine ⟨(rows L K).projection H hc.symm, ?_, ?_⟩
  · exact fun i hi => Submodule.projection_apply_of_mem_left hc.symm (row_mem L K i hi)
  · intro i hi hk
    apply (Submodule.projection_apply_eq_zero_iff hc.symm).mpr
    exact hH (row_mem L (R \ K) i (Finset.mem_sdiff.mpr ⟨hi, hk⟩))

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem descend {R J K : Finset I} (h : IsBlock L R J) (hK : K ⊆ J)
    (g : IsBlock L J K) : IsBlock L R K := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨q, hq, hq'⟩ := g
  refine ⟨q.comp p, ?_, ?_⟩
  · intro i hi
    rw [LinearMap.comp_apply, hp i (hK hi), hq i hi]
  · intro i hi hk
    rw [LinearMap.comp_apply]
    by_cases hj : i ∈ J
    · rw [hp i hj, hq' i hj hk]
    · rw [hp' i hi hj, map_zero]

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem block_flat (hn : ∀ i, L i ≠ 0) {u : E} {R J : Finset I}
    (hr : Incident L u R) (hj : J ⊆ R) (h : IsBlock L R J) : FlatRows L J := by
  obtain ⟨p, hp, hp'⟩ := h
  have hs : rows L J ≤ LinearMap.ker (p - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact sub_eq_zero.mpr (hp i hi)
  intro i hi
  have hir : i ∈ R := (hr i).mp (vanishing L hr hj hi)
  have hz : p (L i) - L i = 0 := hs hi
  have he : p (L i) = L i := sub_eq_zero.mp hz
  by_contra hni
  exact hn i (he.symm.trans (hp' i hir hni))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
