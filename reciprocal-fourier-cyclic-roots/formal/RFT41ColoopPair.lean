module

public import RFT41ColoopSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

theorem coloop_rank (hd : Separated L d) (J : Finset (Old d)) :
    finrank ℂ (rows L (insert d (carry d J))) =
      finrank ℂ (rows L (carry d J)) + 1 := by
  have h : rows L (carry d J) ≤ rows L (Finset.univ.erase d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact row_mem L _ i (carry_sub d J hi)
  have hn : L d ∉ rows L (carry d J) := fun ht => hd (h ht)
  rw [rows, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
  exact Submodule.finrank_sup_span_singleton hn

/-- The actual two Euler summands for each labelled old subset. -/
theorem coloop_pair (hd : Separated L d) (J : Finset (Old d)) :
    term L (carry d J) + term L (insert d (carry d J)) = (-1 : ℤ) ^ J.card := by
  unfold term
  rw [Finset.card_insert_of_notMem (carry_omit d J), coloop_rank d hd,
    carry_size, Nat.cast_add, pow_succ]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
