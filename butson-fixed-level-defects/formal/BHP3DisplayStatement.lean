module

public import BHT4DisplayBoard
public import BHC5CurveRows
public import Mathlib.Data.Fintype.Prod

public section

open scoped Butson.DisplayNumerals

noncomputable section

namespace BHP3Printed
open Butson.OrderedFive.Display (Slot board)
open Butson.SheetMeasure
open scoped BigOperators ComplexConjugate

/-- The displayed order-ten fifth-root seed tensored with itself. -/
@[expose] def square : Matrix (Slot × Slot) (Slot × Slot) ℂ :=
  Matrix.of fun i j => board i.1 j.1 * board i.2 j.2

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Entries are unimodular `k`th roots with row Gram equal to the order times the identity. -/
@[expose] def BH (H : Matrix I I ℂ) (k : ℕ) : Prop :=
  (∀ i j, H i j * conj (H i j) = 1) ∧
  (∀ i l, (∑ j : I, H i j * conj (H l j)) =
    if i = l then (Fintype.card I : ℂ) else 0) ∧
  ∀ i j, H i j ^ k = 1

/-- Positive root orders attainable by independent unit phases on the two axes. -/
@[expose] def levels (H : Matrix I I ℂ) : Set ℕ :=
  {k | 0 < k ∧ ∃ r c : I → ℂ,
    (∀ i, r i * conj (r i) = 1) ∧ (∀ j, c j * conj (c j) = 1) ∧
    BH (Matrix.of fun i j => r i * H i j * c j) k}

/-- Proposition 3 gives exact level five and dephased pairs `(0,0)` and `(419,259)`. -/
@[expose] def statement : Prop :=
  CurveRows.defects board (false,0) = (0,0) ∧
  CurveRows.defects square ((false,0),(false,0)) = (419,259) ∧
  IsLeast (levels board) 5 ∧ IsLeast (levels square) 5 ∧
  Fintype.card (Slot × Slot) = 100

end BHP3Printed
