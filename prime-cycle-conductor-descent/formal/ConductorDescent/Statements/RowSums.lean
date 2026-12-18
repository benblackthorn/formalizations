module

public import ConductorDescent.Statements.ShortSums
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# The two row sums

The energy identity holds at every embedding. When both sums are nonzero,
there is a unique choice of phase on each row that makes its sum a sign.
-/

public section

namespace ConductorDescent

universe u

/-- The energy identity, first in the given embedding and then in every embedding
of the cyclotomic field. -/
@[expose]
def SumEnergy : Prop :=
  ∀ (k : ℕ) (G : Type u) [Group G] [Fintype G], 1 < k → Odd k → 1 < Fintype.card G →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
      let K := Subfield.closure (roots k)
      ‖rowSum A‖ ^ 2 + ‖rowSum B‖ ^ 2 = 2 ∧
      ∃ a b : K, (a : ℂ) = rowSum A ∧ (b : ℂ) = rowSum B ∧
        ∀ σ : K →+* ℂ, ‖σ a‖ ^ 2 + ‖σ b‖ ^ 2 = 2

/-- There is one phase, in the original alphabet, making the row sum a sign. -/
@[expose]
def UniqueSign {G : Type u} [Fintype G] (k : ℕ) (W : G → ℂ) : Prop :=
  ∃! a : ℂ, a ∈ roots k ∧ (rowSum (phase a W) = 1 ∨ rowSum (phase a W) = -1)

/-- Both sums are roots of unity of order dividing `2k` and admit unique signing
when neither sum is zero. -/
@[expose]
def SignedSums : Prop :=
  ∀ (k : ℕ) (G : Type u) [Group G] [Fintype G], 1 < k → Odd k → 1 < Fintype.card G →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G → rowSum A ≠ 0 → rowSum B ≠ 0 →
      rowSum A ∈ roots (2 * k) ∧ rowSum B ∈ roots (2 * k) ∧
      UniqueSign k A ∧ UniqueSign k B

/-- The signed row as a multiset. A positive sum allows removal of a `1` below
the shortage threshold or at every length for a prime power. A negative sum
always allows adjunction of a `1`. -/
@[expose]
def SignedLengths : Prop :=
  ∀ k p : ℕ, 1 < k → Odd k → p = k.minFac →
    ∀ X : Multiset ℂ, (∀ z ∈ X, z ∈ roots k) → 1 < X.card →
      (X.sum = -1 → (1 ::ₘ X).sum = 0 ∧ (1 ::ₘ X).card = X.card + 1) ∧
      (X.sum = 1 → (∀ q, NextFactor k p q → X.card < (p - 1) * (q - 1)) →
        ∃ Y : Multiset ℂ, X = 1 ::ₘ Y ∧ Y.sum = 0 ∧ Y.card = X.card - 1)

end ConductorDescent
