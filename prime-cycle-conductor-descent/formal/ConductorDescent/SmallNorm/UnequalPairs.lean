module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# The most frequent slice coefficient

The number of ordered unequal pairs is at most four times the number of
nonzero frequencies. Some coefficient therefore has at most three exceptions.
Three exceptions already cost too much above seven. At seven they use the
whole allowance and must agree with one another.
-/

public section

namespace ConductorDescent.SmallNorm

open Finset

/-- For `r ≥ 7`, the possible shapes with at most `4(r−1)` unequal ordered pairs. -/
theorem few_exceptions {r : ℕ} (lo : 7 ≤ r) (c : Fin r → ℂ)
    (bound : (∑ i, (univ.filter fun j => c i ≠ c j).card) ≤ 4 * (r - 1)) :
    ∃ i : Fin r, let S := univ.filter fun j => c i ≠ c j
      S.card ≤ 2 ∨ r = 7 ∧ S.card = 3 ∧ ∀ j ∈ S, ∀ k ∈ S, c j = c k := by
  let outside (i : Fin r) := univ.filter fun j => c i ≠ c j
  let cost (i : Fin r) := (outside i).card
  change (∑ i, cost i) ≤ 4 * (r - 1) at bound
  obtain ⟨i, _, min⟩ := exists_min_image univ cost ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨i, ?_⟩
  let S := outside i
  by_cases low : S.card ≤ 2
  · exact .inl low
  have three : S.card = 3 := by
    by_contra ne
    have big : 4 ≤ cost i := show 4 ≤ S.card by omega
    have four := sum_le_sum (s := univ) (f := fun _ : Fin r => 4)
      fun j hj => big.trans (min j hj)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at four
    omega
  have outside_cost (j) (hj : j ∈ S) : Sᶜ ⊆ outside j := by
    intro k hk
    have same : c i = c k := by simpa [S, outside] using hk
    exact mem_filter.mpr ⟨mem_univ _, fun eq => (mem_filter.mp hj).2 (same.trans eq.symm)⟩
  let price (j : Fin r) := if j ∈ S then r - 3 else 3
  have le (j) (hj : j ∈ univ) : price j ≤ cost j := by
    dsimp only [price]
    split
    next h =>
      have hcard := card_le_card (outside_cost j h)
      rw [card_compl, Fintype.card_fin, three] at hcard
      exact hcard
    exact (show 3 = cost i from three.symm).trans_le (min j hj)
  have total : (∑ j, price j) = 3 * (r - 3) + (r - 3) * 3 := by
    rw [← sum_add_sum_compl S]
    have left := sum_congr (s₁ := S) rfl
      (show ∀ j ∈ S, price j = r - 3 from fun j hj => ite_eq_left hj)
    have right := sum_congr (s₁ := Sᶜ) rfl
      (show ∀ j ∈ Sᶜ, price j = 3 from fun j hj => ite_eq_right (mem_compl.mp hj))
    rw [left, right, sum_const, sum_const, card_compl, Fintype.card_fin, three]
    simp
  have lower := sum_le_sum le
  have full : (∑ j, price j) = ∑ j, cost j := by omega
  refine .inr ⟨by omega, three, ?_⟩
  intro j hj k hk
  have exact_price := (sum_eq_sum_iff_of_le le).mp full j (mem_univ j)
  change price j = (outside j).card at exact_price
  have exact_set : Sᶜ = outside j := by
    apply eq_of_subset_of_card_le (outside_cost j hj)
    rw [← exact_price, card_compl, Fintype.card_fin, three]
    exact (ite_eq_left hj).le
  by_contra diff
  have miss : k ∈ Sᶜ := exact_set.symm ▸ (show k ∈ outside j from mem_filter.mpr ⟨mem_univ _, diff⟩)
  exact (mem_compl.mp miss) hk

end ConductorDescent.SmallNorm
