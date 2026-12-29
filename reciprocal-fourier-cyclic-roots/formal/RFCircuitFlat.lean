module

public import RFCircuitData
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit

open Module

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (D : Circuit I E)

theorem Circuit.mem_coannihilator (x : E) :
    x ∈ D.spanRows.dualCoannihilator ↔ D.common x := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h i hi
    exact h _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro h
    have hh : D.spanRows ≤ LinearMap.ker (Dual.eval ℂ E x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact h i hi
    intro φ hφ
    exact hh hφ

theorem Circuit.dimension : finrank ℂ D.spanRows.dualCoannihilator = 1 :=
  Nat.add_left_cancel ((Subspace.finrank_add_finrank_dualCoannihilator_eq D.spanRows).trans
    D.rank.symm)

theorem Circuit.point_line {u : E} (hu : u ≠ 0) (h : D.common u) :
    D.spanRows.dualCoannihilator = Submodule.span ℂ {u} :=
  eq_span_singleton_of_mem_of_finrank_eq_one D.dimension ((D.mem_coannihilator u).mpr h) hu

theorem Circuit.common_multiple {u x : E} (hu : u ≠ 0) (h : D.common u) (hx : D.common x) :
    ∃ t : ℂ, t • u = x := by
  have he := (D.mem_coannihilator x).mpr hx
  rw [D.point_line hu h] at he
  exact Submodule.mem_span_singleton.mp he

/-- No outside label vanishes at this marked point. This follows from
flatness and the rank condition, not from an extra denominator assumption. -/
theorem Circuit.incident {u : E} (hu : u ≠ 0) (h : D.common u) (i : I) :
    D.ell i u = 0 ↔ i ∈ D.R := by
  refine ⟨?_, h i⟩
  intro hi
  apply D.flat
  change D.ell i ∈ D.spanRows
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D.spanRows)]
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro v hv
  obtain ⟨t, rfl⟩ := D.common_multiple hu h ((D.mem_coannihilator v).mp hv)
  rw [map_smul, hi, smul_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit
