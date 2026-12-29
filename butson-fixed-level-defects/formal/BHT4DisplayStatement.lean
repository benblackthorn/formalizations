module

public import BHT4DisplayGroups
public import BHC5CurveRows
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

open scoped Butson.DisplayNumerals

noncomputable section

namespace BHT4Printed
open Butson.OrderedFive.Display (Slot board)
open Butson.SheetMeasure
open Filter Asymptotics
open scoped BigOperators ComplexConjugate

/-- Index set for an ordinary power of the order-ten seed. -/
abbrev Word (r : ℕ) := Fin r → Slot

/-- Ordinary power of the displayed fifth-root matrix, with no conjugated factors. -/
@[expose] def power (r : ℕ) : Matrix (Word r) (Word r) ℂ :=
  Matrix.of fun x y => ∏ t : Fin r, board (x t) (y t)

/-- Constant word at the first row and column of the seed. -/
@[expose] def first (r : ℕ) : Word r := fun _ => (false, 0)

/-- Real defect with both axes fixed at the chosen word. -/
@[expose] def realAt (α : ∀ r : ℕ, Word r) (r : ℕ) : ℝ := (CurveRows.defects (power r) (α r)).1

/-- Rational defect with both axes fixed at the chosen word. -/
@[expose] def rationalAt (α : ∀ r : ℕ, Word r) (r : ℕ) : ℝ := (CurveRows.defects (power r) (α r)).2

/-- Hadamard and exact level-five conditions for a specified tensor height. -/
@[expose] def levelFive (r : ℕ) : Prop :=
  let H := power r
  (∀ i j, H i j * conj (H i j) = 1) ∧
  (∀ i k, (∑ t : Word r, H i t * conj (H k t)) =
    if i = k then (Fintype.card (Word r) : ℂ) else 0) ∧
  (∀ i j, H i j ^ 5 = 1) ∧ IsLeast (CurveRows.attainable H) 5

/-- Dimension bounds, defect equivalents and gap estimates at the chosen anchors. -/
@[expose] def statementAt (α : ∀ r : ℕ, Word r) : Prop :=
  let c := dimension C
  let g := dimension G
  (1 ≤ c ∧ c ≤ 6 ∧ 2 ≤ g - c) ∧
  (∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    IsEquivalent atTop (realAt α)
      (fun r : ℕ => A * ((10 : ℝ)^r)^2 * (r : ℝ)^(-((c : ℝ)/2))) ∧
    IsEquivalent atTop (rationalAt α)
      (fun r : ℕ => B * ((10 : ℝ)^r)^2 * (r : ℝ)^(-((g : ℝ)/2)))) ∧
  IsBigO atTop (fun r => rationalAt α r / realAt α r)
    (fun r : ℕ => 1 / Real.log ((10 : ℝ)^r)) ∧
  (∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℕ in atTop,
    K * (((10 : ℝ)^r)^2 / Real.log ((10 : ℝ)^r)^3) ≤ realAt α r - rationalAt α r) ∧
  ∀ r : ℕ, 0 < r → Fintype.card (Word r) = 10^r ∧ levelFive r

/-- Theorem 4 gives the defect rates and exact level five with the first word fixed. -/
@[expose] def statement : Prop := statementAt first

end BHT4Printed
