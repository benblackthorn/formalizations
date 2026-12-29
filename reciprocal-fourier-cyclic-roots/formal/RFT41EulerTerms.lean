module

public import RFT41EulerSubsets
public import RFT41EulerRanks

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (d : I)

/-- Alternating rank deficit of a subset of arrangement labels. -/
noncomputable abbrev term (L : I → Dual ℂ E) (J : Finset I) :=
  (-1 : ℤ) ^ J.card * ((finrank ℂ E : ℤ) - finrank ℂ (rows L J))

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem absent (J : Finset (Old d)) :
    term L (carry d J) = term (old L d) J := by
  rw [term, term, carry_span, carry_size]

theorem present (hn : L d ≠ 0) (J : Finset (Old d)) :
    term L (insert d (carry d J)) = -term (sliced L d) J := by
  rw [term, term, Finset.card_insert_of_notMem (carry_omit d J), carry_size,
    pow_succ, wall_rank d hn, trace_rank d hn, Nat.cast_add, Nat.cast_add]
  ring

theorem euler_step (hn : L d ≠ 0) :
    projectiveEuler L = projectiveEuler (old L d) - projectiveEuler (sliced L d) := by
  have h := sum_by_label d (term L)
  simp only [absent, present d hn, Finset.sum_neg_distrib] at h
  rw [sub_eq_add_neg]
  exact h

/-- The quotient wall has dimension one lower before projectivizing.
The twist changes a subtraction in Euler characteristic to an addition. -/
theorem signed_step (hn : L d ≠ 0) (h₂ : 1 < finrank ℂ E) :
    beta L = beta (old L d) + beta (sliced L d) := by
  have hd := wall_rank d hn
  have h : finrank ℂ E - 1 = (finrank ℂ (Wall L d) - 1) + 1 := by omega
  unfold beta
  rw [euler_step d hn, h, pow_succ]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
