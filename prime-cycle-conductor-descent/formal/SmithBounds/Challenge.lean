module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Smith exponents and minors
-/

public section

namespace ConductorDescent

/-- An ordered choice of two coordinates in one row, allowing repetitions. -/
abbrev Incidence (h : ℕ) := Bool × Fin h × Fin h

/-- The two incidences in each of the `n` comparisons. -/
abbrev Comparisons (h n : ℕ) := Fin n → Incidence h × Incidence h

/-- The incidence evaluated at the coordinates of the two rows. -/
@[expose]
def incidenceValue {h : ℕ} (x : Bool → Fin h → ℤ) (e : Incidence h) : ℤ :=
  x e.1 e.2.1 - x e.1 e.2.2

/-- Some comparison uses a nonzero difference of variables from each row. -/
@[expose]
def HasCross {h n : ℕ} (M : Comparisons h n) : Prop :=
  ∃ i, let a := (M i).1
       let b := (M i).2
       a.1 ≠ b.1 ∧ a.2.1 ≠ a.2.2 ∧ b.2.1 ≠ b.2.2

/-- The target vector is an integral combination of the unmarked columns. -/
@[expose]
def InComparisonImage {h n : ℕ} [NeZero h] (M : Comparisons h n) (y : Fin n → ℤ) : Prop :=
  ∃ x : Bool → Fin h → ℤ, (∀ b, x b 0 = 0) ∧
    ∀ i, incidenceValue x (M i).1 - incidenceValue x (M i).2 = y i

/-- Multiplication by `d` annihilates every torsion class of the cokernel. -/
@[expose]
def KillsComparisonTorsion {h n : ℕ} [NeZero h] (M : Comparisons h n) (d : ℕ) : Prop :=
  ∀ y : Fin n → ℤ,
    (∃ a : ℕ, 0 < a ∧ InComparisonImage M (fun i => (a : ℤ) * y i)) →
    InComparisonImage M (fun i => (d : ℤ) * y i)

/-- The exponent of the torsion, equal to one when the torsion is trivial. -/
@[expose]
def IsSmithExponent {h n : ℕ} [NeZero h] (M : Comparisons h n) (d : ℕ) : Prop :=
  0 < d ∧ KillsComparisonTorsion M d ∧
    ∀ e : ℕ, 0 < e → KillsComparisonTorsion M e → d ≤ e

/-- The odd bound `Bₕ` for `h` slots in each row. -/
@[expose]
def comparisonBound (h : ℕ) : ℕ :=
  if 2 ≤ h then
    let m := 2 ^ (h - 2)
    m ^ 2 + (m - 1) ^ 2
  else 1

end ConductorDescent

namespace ConductorDescent

-- Use the instance from the module of linear equivalences, as in the statement file.
attribute [-instance] DFinsupp.instEquivLikeLinearEquiv in
/-- In integral coordinates on the target, the image is determined by
the successive Smith divisibilities. Zero entries impose equality to zero. -/
@[expose]
def ComparisonDiagonal {h n : ℕ} [NeZero h] (M : Comparisons h n)
    (z : Fin n → ℕ) : Prop :=
  (∀ i j : Fin n, i ≤ j → z i ∣ z j) ∧
    ∃ U : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ),
      ∀ y, InComparisonImage M y ↔ ∀ i, (z i : ℤ) ∣ U y i

/-- The last nonzero Smith entry, or one if there is no such entry. -/
@[expose]
def LastInvariant {n : ℕ} (z : Fin n → ℕ) (d : ℕ) : Prop :=
  ((∀ i, z i = 0) ∧ d = 1) ∨
    ∃ i : Fin n, z i ≠ 0 ∧ z i = d ∧ ∀ j, i < j → z j = 0

/-- The last invariant of any Smith form gives exactly the exponent of the
torsion in the cokernel, with exponent one for the trivial torsion group. -/
theorem smith_equation :
  ∀ (h n : ℕ) [NeZero h] (M : Comparisons h n) (z : Fin n → ℕ),
    ComparisonDiagonal M z → ∀ d, LastInvariant z d ↔ IsSmithExponent M d := by
  sorry

/-- Keep only the coordinates of one row, setting the other row to zero. -/
@[expose]
def localIncidence {h : ℕ} [NeZero h] (b : Bool) (e : Incidence h) : Incidence h :=
  if e.1 = b then e else (b, 0, 0)

/-- The comparison matrix restricted to one row, retaining zero equations. -/
@[expose]
def localComparisons {h n : ℕ} [NeZero h] (M : Comparisons h n) (b : Bool) :
    Comparisons h n :=
  fun i => (localIncidence b (M i).1, localIncidence b (M i).2)

/-- With no cross comparison the exponent is the least common multiple
of the two local exponents. Each odd prime power occurs on one side. -/
theorem local_exponents :
  ∀ (h n : ℕ) [NeZero h] (M : Comparisons h n), 2 ≤ h → ¬ HasCross M →
    let m := 2 ^ (h - 2)
    ∃ e : Bool → ℕ,
      (∀ b, IsSmithExponent (localComparisons M b) (e b) ∧ e b ≤ 2 * m ∧
        ∀ u : ℕ, Odd u → u ∣ e b → u ≤ 2 * m - 1) ∧
      IsSmithExponent M (Nat.lcm (e false) (e true)) ∧
      ∀ q a : ℕ, q.Prime → Odd q → 1 ≤ a → q ^ a ∣ Nat.lcm (e false) (e true) →
        (∃ b, q ^ a ∣ e b) ∧ q ^ a ≤ 2 * m - 1 := by
  sorry

/-- A cross comparison bounds the whole odd part at once. -/
theorem cross_exponent :
  ∀ (h n : ℕ) [NeZero h] (M : Comparisons h n), HasCross M →
    ∀ d, IsSmithExponent M d → ∀ u : ℕ, Odd u → u ∣ d → u ≤ comparisonBound h := by
  sorry

end ConductorDescent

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
theorem laplace_bound :
  ∀ (h t : ℕ) [NeZero h] (M : Comparisons h t) (J : Fin t ↪ Bool × Fin h),
    2 ≤ h → 1 ≤ t → (∀ i, (J i).2 ≠ 0) → HasCross M → minor M J ≠ 0 →
    let a := pureRows M false
    let b := pureRows M true
    let c := crossRows M
    let u := (Finset.univ.filter fun i => (J i).1 = false).card
    1 ≤ c ∧ a + b + c = t ∧ a ≤ u ∧ u ≤ a + c ∧
      (minor M J).natAbs ≤ c.choose (u - a) * 2 ^ (a + b) ∧
      c.choose (u - a) * 2 ^ (a + b) ≤ 2 ^ (t - 1) := by
  sorry

/-- A full odd determinant needs separate estimates for one, two and
at least three cross comparisons. The small case m = 1 is included. -/
theorem cross_minor_cases :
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
    (∀ u : ℕ, Odd u → u ∣ D → u ≤ comparisonBound h) := by
  sorry

end ConductorDescent
