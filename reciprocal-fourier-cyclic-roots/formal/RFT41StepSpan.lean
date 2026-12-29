module

import RFT41CaptureRecover
public import RFT41SliceWall
public import RFEulerInvariant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Option

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

theorem old_size : Fintype.card (Old d) + 1 = Fintype.card I :=
  Fintype.card_option.symm.trans (Fintype.card_congr (Equiv.optionSubtypeNe d))

omit [FiniteDimensional ℂ E] in
theorem spans_old (hd : rows L (Finset.univ.erase d) = ⊤) :
    Essential (old L d) := by
  apply top_unique
  rw [← hd]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact row_mem (old L d) _ ⟨i, (Finset.mem_erase.mp hi).1⟩ (Finset.mem_univ _)

omit [FiniteDimensional ℂ E] in
theorem spans_wall (hd : rows L (Finset.univ.erase d) = ⊤) (hn : L d ≠ 0) :
    Essential (sliced L d) := by
  let T := rows (sliced L d) Finset.univ
  have h : rows (old L d) Finset.univ ≤ T.comap (traceMap L d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, _, rfl⟩
    exact row_mem (sliced L d) _ i (Finset.mem_univ _)
  have ht : rows (old L d) Finset.univ = ⊤ := spans_old d hd
  rw [ht] at h
  obtain ⟨a, ha⟩ := choose_test d hn
  apply top_unique
  intro f _
  have he : traceMap L d (extendMap d ha f) ∈ T :=
    h (show extendMap d ha f ∈ (⊤ : Submodule ℂ (Dual ℂ E)) from Submodule.mem_top)
  rw [trace_extend] at he
  exact he

omit [DecidableEq I] [FiniteDimensional ℂ E] in
theorem span_dimension (he : Essential L) : finrank ℂ E ≤ Fintype.card I := by
  have h : Submodule.span ℂ (Set.range L) = ⊤ := by
    simpa only [Essential, rows, Finset.coe_univ, Set.image_univ] using he
  simpa only [Subspace.dual_finrank_eq] using finrank_le_of_span_eq_top h

omit [FiniteDimensional ℂ E] in
theorem two_old (hd : rows L (Finset.univ.erase d) = ⊤) (hn : 1 < finrank ℂ E) :
    1 < Fintype.card (Old d) :=
  hn.trans_le (span_dimension (spans_old d hd))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
