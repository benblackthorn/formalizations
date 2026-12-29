module

public import BHP3DiagonalPairs

import Mathlib.Data.Fintype.BigOperators

public section

/- Ten actual row sums and nine column sums. Omit only the column at
(false,0); its sum is recovered from equality of the grand totals. -/
namespace BHP3Rect.Spectrum.Listed
open BHP3Rect.Gauss

/-- Distinguished index whose column sum follows from all the other margins. -/
@[expose] def anchor : Axis := (false,0)
/-- All row labels and all column labels except the distinguished column. -/
abbrev Marker := Axis ⊕ {j : Axis // j ≠ anchor}

/-- Indicator of the row or non-anchor column specified by a margin label. -/
@[expose] noncomputable def flag : Marker → Site → ℂ
  | .inl i => fun p => if p.1 = i then 1 else 0
  | .inr j => fun p => if p.2 = j.val then 1 else 0

/-- Matrix that takes all row sums and the independent column sums. -/
@[expose] noncomputable def margins : Matrix Marker Site ℂ := Matrix.of flag

theorem rows (x : Site → ℂ) (i : Axis) :
    margins.mulVec x (.inl i) = ∑ j : Axis, x (i,j) := by
  change (∑ a : Site, margins (.inl i) a * x a) = _
  rw [Fintype.sum_prod_type_right]
  simp [margins, flag, ite_mul]

theorem columns (x : Site → ℂ) (j : {a : Axis // a ≠ anchor}) :
    margins.mulVec x (.inr j) = ∑ i : Axis, x (i,j.val) := by
  change (∑ a : Site, margins (.inr j) a * x a) = _
  rw [Fintype.sum_prod_type]
  simp [margins, flag, ite_mul]

theorem zero_iff (x : Site → ℂ) : margins.mulVec x = 0 ↔ W x := by
  constructor
  · intro h
    have hr (i : Axis) : (∑ j : Axis, x (i,j)) = 0 := by rw [← rows, h]; rfl
    have hc (j : Axis) (hj : j ≠ anchor) : (∑ i : Axis, x (i,j)) = 0 := by
      exact (columns x ⟨j,hj⟩).symm.trans (congrFun h (.inr ⟨j,hj⟩))
    refine ⟨hr,?_⟩
    intro j
    by_cases hj : j = anchor
    · subst j
      calc
        _ = ∑ j : Axis, (if j = anchor then ∑ i : Axis, x (i,anchor) else 0) := by simp
        _ = ∑ j : Axis, ∑ i : Axis, x (i,j) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases e : j = anchor
          · rw [e, ite_eq_left rfl]
          · rw [ite_eq_right e, hc j e]
        _ = 0 := by rw [Finset.sum_comm]; simp [hr]
    · exact hc j hj
  · intro h
    funext m
    rcases m with (i|j)
    · exact (rows x i).trans (h.1 i)
    · exact (columns x j).trans (h.2 j.val)

/-- Recover the column function by extending it by zero at the anchor. -/
private noncomputable def spareAt (x : Marker → ℂ) (j : Axis) : ℂ :=
  if h : j = anchor then 0 else x (.inr ⟨j,h⟩)

/-- Realize the prescribed margins on the union of the anchor row and anchor column. -/
noncomputable def restore (x : Marker → ℂ) (p : Site) : ℂ :=
  (if p.1 = anchor then spareAt x p.2 else 0) +
  (if p.2 = anchor then x (.inl p.1) -
    (if p.1 = anchor then ∑ j : Axis, spareAt x j else 0) else 0)

theorem all_margins (x : Marker → ℂ) : margins.mulVec (restore x) = x := by
  funext m
  rcases m with (i|⟨j,hj⟩)
  · rw [rows]
    by_cases h : i = anchor <;>
      simp [restore, h, Finset.sum_add_distrib]
  · rw [columns]
    simp [restore, hj, spareAt]

theorem marker_card : Fintype.card Marker = 19 := by decide

end BHP3Rect.Spectrum.Listed
