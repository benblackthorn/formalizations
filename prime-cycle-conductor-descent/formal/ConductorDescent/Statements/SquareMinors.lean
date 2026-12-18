module

public import ConductorDescent.Statements.ComparisonMatrices
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Minor bounds with a cross comparison
-/

public section

namespace ConductorDescent

namespace Comparison

/-- Evaluation on the coordinate vector belonging to one column. -/
@[expose]
def entry {h : ℕ} (v : Incidence h × Incidence h) (j : Bool × Fin h) : ℤ :=
  let x : Bool → Fin h → ℤ := fun b i => if (b, i) = j then 1 else 0
  incidenceValue x v.1 - incidenceValue x v.2

/-- Which of the two sets of unmarked variables occur in the row. -/
@[expose]
def Uses {h : ℕ} [NeZero h] (v : Incidence h × Incidence h) (b : Bool) : Prop :=
  ∃ i : Fin h, i ≠ 0 ∧ entry v (b, i) ≠ 0

open scoped Classical

/-- Number of comparisons involving one given row and no other. -/
@[expose]
noncomputable def pureRows {h t : ℕ} [NeZero h] (M : Comparisons h t) (b : Bool) : ℕ :=
  (Finset.univ.filter fun i => Uses (M i) b ∧ ¬ Uses (M i) (!b)).card

/-- Number of comparisons involving both sets of variables. -/
@[expose]
noncomputable def crossRows {h t : ℕ} [NeZero h] (M : Comparisons h t) : ℕ :=
  (Finset.univ.filter fun i => Uses (M i) false ∧ Uses (M i) true).card

/-- The determinant on the `t` listed rows and the distinct columns selected by `J`. -/
@[expose]
noncomputable def minor {h t : ℕ} (M : Comparisons h t) (J : Fin t ↪ Bool × Fin h) : ℤ :=
  (Matrix.of fun i j => entry (M i) (J j)).det

end Comparison

open Comparison

/-- The bound from expanding along the chosen columns on the first side.
The counts refer to the original rows before restricting the columns. -/
@[expose]
def LaplaceBound : Prop :=
  ∀ (h t : ℕ) [NeZero h] (M : Comparisons h t) (J : Fin t ↪ Bool × Fin h),
    2 ≤ h → 1 ≤ t → (∀ i, (J i).2 ≠ 0) → HasCross M → minor M J ≠ 0 →
    let a := pureRows M false
    let b := pureRows M true
    let c := crossRows M
    let u := (Finset.univ.filter fun i => (J i).1 = false).card
    1 ≤ c ∧ a + b + c = t ∧ a ≤ u ∧ u ≤ a + c ∧
      (minor M J).natAbs ≤ c.choose (u - a) * 2 ^ (a + b) ∧
      c.choose (u - a) * 2 ^ (a + b) ≤ 2 ^ (t - 1)

/-- A full odd determinant needs separate estimates for one, two and
at least three cross comparisons. The small case m = 1 is included. -/
@[expose]
def CrossMinorCases : Prop :=
  ∀ (h t : ℕ) [NeZero h] (M : Comparisons h t) (J : Fin t ↪ Bool × Fin h),
    2 ≤ h → 1 ≤ t → (∀ i, (J i).2 ≠ 0) → HasCross M → minor M J ≠ 0 →
    let l := h - 1
    let m := 2 ^ (h - 2)
    let c := crossRows M
    let D := (minor M J).natAbs
    ((t < 2 * l ∨ Even D ∨ m = 1) → ∀ u : ℕ, Odd u → u ∣ D → u ≤ m ^ 2) ∧
    (t = 2 * l → Odd D → 2 ≤ m →
      (c = 1 → D ≤ (2 * m - 1) * (m - 1)) ∧
      (c = 2 → D ≤ m ^ 2 ∨
        (pureRows M false = l - 1 ∧ pureRows M true = l - 1 ∧ D ≤ comparisonBound h)) ∧
      (3 ≤ c → 2 * D ≤ 3 * m ^ 2)) ∧
    (∀ u : ℕ, Odd u → u ∣ D → u ≤ comparisonBound h)

end ConductorDescent
