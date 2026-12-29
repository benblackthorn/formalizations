module

public import Order25FifthCensusStatement

public section

/- The seven printed counts, including the intersection after adjoining
   transpose, and a symmetric representative in the same ordinary class. -/
namespace LegendrePairs.Order25.FifthCensus

/-- The counts with and without transpose and symmetric representatives for stable classes. -/
@[expose]
def printedCensus : Prop :=
  Nat.card (Catalogue row ordinaryCell) = 284041 ∧
  Nat.card (Catalogue column ordinaryCell) = 284041 ∧
  Nat.card (Catalogue both ordinaryCell) = 5536 ∧
  Nat.card (Catalogue eligible ordinaryCell) = 562546 ∧
  Nat.card (Catalogue eligible enlargedCell) = 281683 ∧
  Nat.card (Catalogue both enlargedCell) = 3178 ∧
  Nat.card (Catalogue stationary ordinaryCell) = 820 ∧
  ∀ H : Square, stationary H →
    ∃ K : Square, eligible K ∧ ordinary H K ∧ ∀ i j, K i j = K j i

end LegendrePairs.Order25.FifthCensus
