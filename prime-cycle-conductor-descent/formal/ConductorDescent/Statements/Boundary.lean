module

public import ConductorDescent.Statements.Pairs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Solvable

/-!
# Conductor descent at order `2p - 1`

The row conclusions apply to every pair. Equality of the normalized sets and the
count of all ordered pairs also apply when the sets are empty.
-/

public section

namespace ConductorDescent

universe u

/-- The odd-order theorem of Feit and Thompson specialized to the given finite group. -/
@[expose]
def FeitThompson (G : Type u) [Group G] [Fintype G] : Prop :=
  Odd (Fintype.card G) → Group.IsSolvable G

/-- The unique phase giving sum `-1` leaves one copy of `1` and two of each other
`p`th root, with no entries outside that alphabet. -/
@[expose]
def HasBoundaryNormalization {G : Type u} [Fintype G] (k p : ℕ) (W : G → ℂ) : Prop :=
  ∃ a : ℂ, IsUniqueNormalizingPhase k W a ∧ IsRow p (phase a W) ∧
    ∀ z ∈ roots p, occurrences (phase a W) z = (if z = 1 then 1 else 2)

/-- The boundary theorem for an odd alphabet of least prime divisor `p`, conditional
on the odd-order theorem for `G`. The conductors refer to the original rows. -/
@[expose]
def BoundaryDescent : Prop :=
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → p = k.minFac → Fintype.card G = 2 * p - 1 → FeitThompson G →
      (∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
        HasBoundaryNormalization k p A ∧ HasBoundaryNormalization k p B ∧
        rowConductor A = p ∧ rowConductor B = p) ∧
      normalizedPairs k G = normalizedPairs p G ∧
      (legendrePairs k G).ncard = (k / p) ^ 2 * (legendrePairs p G).ncard

end ConductorDescent
