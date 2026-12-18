module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Ring.Parity

/-!
# Exponents of integer comparison matrices

The two rows are indexed by a Boolean. Slot zero has fixed coordinate zero on
each row. A list of comparisons gives the map represented by the matrix. We
specify its largest Smith invariant by the torsion in the integer cokernel.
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
