module

public import RFT41StepSpan
public import RFT41CaptureLength
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dual.Lemmas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

omit [FiniteDimensional ℂ E] in
/-- One financing label works for all original occurrences, even if
two restricted linear forms become proportional or identical. -/
theorem full_direction_good [Nontrivial I] (he : Essential L) (j : I) :
    Good L (direction j) := by
  refine ⟨?_, direction_total j, ?_⟩
  · intro i
    have h : ({i} : Finset I) ≠ Finset.univ := by
      obtain ⟨k, hk⟩ := exists_ne i
      intro h
      exact hk (Finset.mem_singleton.mp (h.symm ▸ Finset.mem_univ k))
    simpa only [Finset.sum_singleton] using
      direction_breaks j {i} (Finset.singleton_nonempty _) h
  · intro R hr
    have hp : R ≠ Finset.univ := by
      intro h
      have ht := hr.2.2.1
      unfold ProperRows at ht
      have he' : rows L Finset.univ = ⊤ := he
      rw [h, he', finrank_top, Subspace.dual_finrank_eq] at ht
      exact (lt_irrefl _) ht
    exact direction_breaks j R hr.1 hp hr.2.2.2.1

omit [FiniteDimensional ℂ E] in
theorem both_weights (hd : rows L (Finset.univ.erase d) = ⊤) (hj : P.j ≠ d)
    (hn : L d ≠ 0) (h₂ : 1 < finrank ℂ E) :
    Good (old L d) (oldW P d hj) ∧ Good (sliced L d) (oldW P d hj) := by
  let : Nontrivial (Old d) := Fintype.one_lt_card_iff_nontrivial.mp (two_old d hd h₂)
  exact ⟨full_direction_good (spans_old d hd) (lower P d hj).j,
    full_direction_good (spans_wall d hd hn) (lower P d hj).j⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
