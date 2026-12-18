module

public import ConductorDescent.Statements.ComparisonMatrices
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Local exponents and Smith diagonals
-/

public section

namespace ConductorDescent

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
@[expose]
def SmithEquation : Prop :=
  ∀ (h n : ℕ) [NeZero h] (M : Comparisons h n) (z : Fin n → ℕ),
    ComparisonDiagonal M z → ∀ d, LastInvariant z d ↔ IsSmithExponent M d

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
@[expose]
def LocalExponents : Prop :=
  ∀ (h n : ℕ) [NeZero h] (M : Comparisons h n), 2 ≤ h → ¬ HasCross M →
    let m := 2 ^ (h - 2)
    ∃ e : Bool → ℕ,
      (∀ b, IsSmithExponent (localComparisons M b) (e b) ∧ e b ≤ 2 * m ∧
        ∀ u : ℕ, Odd u → u ∣ e b → u ≤ 2 * m - 1) ∧
      IsSmithExponent M (Nat.lcm (e false) (e true)) ∧
      ∀ q a : ℕ, q.Prime → Odd q → 1 ≤ a → q ^ a ∣ Nat.lcm (e false) (e true) →
        (∃ b, q ^ a ∣ e b) ∧ q ^ a ≤ 2 * m - 1

/-- A cross comparison bounds the whole odd part at once. -/
@[expose]
def CrossExponent : Prop :=
  ∀ (h n : ℕ) [NeZero h] (M : Comparisons h n), HasCross M →
    ∀ d, IsSmithExponent M d → ∀ u : ℕ, Odd u → u ∣ d → u ≤ comparisonBound h

end ConductorDescent
