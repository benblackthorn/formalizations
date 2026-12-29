module

public import Cyc22PhysicalProjectiveCoordinateBasis

public section

/-! Literal shore sizes for an actual balanced dense proper C22 label set. Balance gives
equality of the two original selected sizes. Nonemptiness and full rank of the all-label set
give the unconditional band 1 through 21. A cutoff at 11 is not established here. It would need
actual complement transport of both flatness and no-coloop, followed by a typed exclusion of
smaller balanced proper cyclic flats. The signed residual-invariance statement does not provide
that typed transport; the complement need not be rank-indecomposable. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem c22Actual_weight_sum_eq_shore_card_difference (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) :
    (∑ i ∈ E, (c22PhysicalProjectiveDecone q).weight i) =
      -(E.toLeft.card : ℂ) + (E.toRight.card : ℂ) := by
  let D := c22PhysicalProjectiveDecone q
  calc
    _ = (∑ i ∈ E.toLeft, D.weight (Sum.inl i)) +
        (∑ j ∈ E.toRight, D.weight (Sum.inr j)) := by
      simpa only [Finset.toLeft_disjSum_toRight] using
        Finset.sum_disjSum E.toLeft E.toRight D.weight
    _ = _ := by
      simp only [D, c22PhysicalProjectiveDecone, c22PhysicalWeight, Finset.sum_const,
        nsmul_eq_mul, mul_neg, mul_one]

theorem c22Actual_balance_iff_equal_shore_cards (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) :
    (∑ i ∈ E, (c22PhysicalProjectiveDecone q).weight i) = 0 ↔
      E.toLeft.card = E.toRight.card := by
  rw [c22Actual_weight_sum_eq_shore_card_difference q E]
  constructor
  · intro h
    have heq : (E.toRight.card : ℂ) = (E.toLeft.card : ℂ) := by
      simpa only [neg_neg] using eq_neg_of_add_eq_zero_right h
    exact (Nat.cast_inj (R := ℂ)).mp heq.symm
  · intro h
    rw [h, neg_add_cancel]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
