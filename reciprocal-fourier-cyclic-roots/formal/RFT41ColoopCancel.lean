module

public import RFT41ColoopPair

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- Partition once more on the surviving old gauge label. -/
theorem gauge_cancel (j : I) : (∑ R : Finset I, (-1 : ℤ) ^ R.card) = 0 := by
  rw [sum_by_label j (fun R => (-1 : ℤ) ^ R.card), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro R _
  rw [Finset.card_insert_of_notMem (carry_omit j R), pow_succ]
  ring

theorem coloop_euler (hd : Separated L d) (hj : P.j ≠ d) : projectiveEuler L = 0 := by
  have h := sum_by_label d (term L)
  rw [← Finset.sum_add_distrib] at h
  refine h.trans (Eq.trans ?_ (gauge_cancel (I := Old d) ⟨P.j, hj⟩))
  exact Finset.sum_congr rfl fun J _ => coloop_pair d hd J

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
