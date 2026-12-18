module

public import ConductorDescent.Statements.ResidueWords

/-!
# Conductors and residue words at length twenty-nine

For normalized pairs over a power of five, the conductors agree and divide 25.
With a common primitive root, the four-against-fourteen test rules out one
configuration of width four. It leaves open whether conductor 25 occurs.
-/

public section

namespace ConductorDescent

/-- The four-against-fourteen exclusion at length twenty-nine. The two five-site
masks at 1 agree after a translated reflection. The masks at 2 are unrestricted. -/
@[expose]
def LinkedFourFourteen : Prop :=
  ∀ u v : ResidueWord, occupiedResidues u = {0, 1, 2, 3} → occupiedResidues v = {0, 1, 2, 3} →
    (residueMask u 0).card = 4 → (residueMask v 0).card = 14 →
    (residueMask u 1).card = 5 → (residueMask v 1).card = 5 →
    (∃ t : CyclicTime 29, (residueMask u 1).image (fun j => t * j⁻¹) = residueMask v 1) →
    ¬ ∃ (ξ : ℂ) (A B : CyclicTime 29 → ℂ), IsPrimitiveRoot ξ 25 ∧
      (A, B) ∈ normalizedPairs 25 (CyclicTime 29) ∧
      IsResidueWord ξ A u ∧ IsResidueWord ξ B v

/-- For a normalized first row in the four-against-fourteen case the remaining
masks partition twenty sites into positive multiples of five. -/
@[expose]
def RemainingMaskSizes : Prop :=
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 25 → ∀ (A : CyclicTime 29 → ℂ) (u : ResidueWord),
    rowSum A = -1 → IsResidueWord ξ A u → occupiedResidues u = {0, 1, 2, 3} →
    (residueMask u 0).card = 4 → (residueMask u 1).card = 5 →
    let m := (residueMask u 2).card
    let n := (residueMask u 3).card
    m + n = 20 ∧ 0 < m ∧ 5 ∣ m ∧ 0 < n ∧ 5 ∣ n ∧ (m = 5 ∨ m = 10 ∨ m = 15)

/-- The conductor and entry conclusions at length twenty-nine hold without
an assumption on either residue word. -/
@[expose]
def ConductorsAtTwentyNine : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ A B : CyclicTime 29 → ℂ,
    (A, B) ∈ normalizedPairs (5 ^ a) (CyclicTime 29) →
    rowConductor A = rowConductor B ∧ rowConductor A ∣ 25 ∧
    IsRow 25 A ∧ IsRow 25 B

/-- At length twenty-nine all powers of five from 25 on give the same normalized set. -/
@[expose]
def FixedAtTwentyFive : Prop :=
  ∀ a : ℕ, 2 ≤ a →
    normalizedPairs (5 ^ a) (CyclicTime 29) = normalizedPairs 25 (CyclicTime 29)

end ConductorDescent
