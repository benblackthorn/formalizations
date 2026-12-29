module

public import BHP3DiagonalPrice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

public section

/- Indices for ordered matrix entries; no transpose identifications. -/
namespace BHP3Rect.Spectrum.Listed

/-- Ordered pairs of basis positions with the same spectral label. -/
abbrev EqualPairs := {p : Pack × Pack // addressOf p.2 = addressOf p.1}
/-- Equal-label pairs after deleting the eigenspace of the gauge. -/
abbrev OutsidePairs :=
  {p : Pack × Pack // addressOf p.1 ≠ gauge ∧ addressOf p.2 = addressOf p.1}

theorem equal_card : Fintype.card EqualPairs = 618 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  exact pairs_total

theorem gauge_card : Fintype.card {i : Pack // addressOf i = gauge} = 19 := by
  rw [Fintype.card_subtype, Finset.card_filter, fiber]; rfl

private theorem outside_row (i : Pack) :
    (∑ j : Pack, if addressOf i ≠ gauge ∧ addressOf j = addressOf i then (1 : ℕ) else 0) =
      if addressOf i = gauge then 0 else weight (addressOf i) := by
  by_cases he : addressOf i = gauge
  · simp [he]
  · simpa [he] using fiber (addressOf i)

private theorem price_gauge :
    (∑ i : Pack, if addressOf i = gauge then (19 : ℕ) else 0) = 361 := by
  rw [mass (fun p => if p = gauge then 19 else 0)]
  simp [mul_ite, gauge, weight, stableMult]

theorem outside_card : Fintype.card OutsidePairs = 257 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [outside_row]
  have h : (∑ i : Pack, if addressOf i = gauge then 0 else weight (addressOf i)) + 361 =
      618 := by
    rw [← price_gauge, ← Finset.sum_add_distrib, ← pairs_total]
    apply Finset.sum_congr rfl
    intro i _
    rw [fiber]
    by_cases he : addressOf i = gauge
    · simp only [he, ite_true]; rfl
    · rw [ite_eq_right he, ite_eq_right he, add_zero]
  exact Nat.add_right_cancel (h.trans (by decide : 618 = 257 + 361))

end BHP3Rect.Spectrum.Listed
