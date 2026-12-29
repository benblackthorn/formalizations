module

import RFT41CaptureRecover
public import RFT41EulerImage
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (d : I)

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem trace_line (hn : L d ≠ 0) (J : Finset (Old d)) :
    LinearMap.ker (readSpan L d J) = Submodule.span ℂ {marked L d J} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨a, ha⟩ := choose_test d hn
    have he := extend_trace d ha f.val
    have h : traceMap L d f.val = 0 := hf
    rw [h, map_zero] at he
    apply Submodule.mem_span_singleton.mpr
    exact ⟨f.val a, Subtype.ext (sub_eq_zero.mp he.symm).symm⟩
  · apply Submodule.span_le.mpr
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    exact trace_new d

omit [Fintype I] in
theorem trace_rank (hn : L d ≠ 0) (J : Finset (Old d)) :
    finrank ℂ (rows L (insert d (carry d J))) = finrank ℂ (rows (sliced L d) J) + 1 := by
  have h : marked L d J ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have hr := (readSpan L d J).finrank_range_add_finrank_ker
  rw [trace_span, trace_line d hn, finrank_span_singleton h] at hr
  exact hr.symm

omit [Fintype I] [DecidableEq I] in
theorem wall_rank (hn : L d ≠ 0) :
    finrank ℂ E = finrank ℂ (Wall L d) + 1 := by
  obtain ⟨a, ha⟩ := choose_test d hn
  have h : LinearMap.range (L d) = ⊤ := by
    apply top_unique
    intro c _
    exact ⟨c • a, by rw [map_smul, ha, smul_eq_mul, mul_one]⟩
  have hr := (L d).finrank_range_add_finrank_ker
  rw [h, finrank_top, CommSemiring.finrank_self, add_comm] at hr
  exact hr.symm

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
