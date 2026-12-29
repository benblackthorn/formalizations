module

public import Cyc22PaleyFiveRank
public import Cyc22PaleySixEightCount

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Exactly five simple fitting counts survive this pair of exclusions.
FiveBands and CentralMirror are independent diagonal obligations. -/
abbrev FiveOtherCounts (q : C22ProjectiveRoot) : Prop :=
  ∀ m n : ℕ, ((m,n) = (4,4) ∨ (m,n) = (6,7) ∨ (m,n) = (7,8) ∨
    (m,n) = (8,9) ∨ (m,n) = (9,10)) → (positiveSites q m n).card = chartCount m n

theorem seven_of_five {q : C22ProjectiveRoot} (h : FiveOtherCounts q) : SevenCounts q := by
  intro m n hs hx hy hz he
  unfold RemainingShape at hs
  rcases hs with g|g|g|g|g|g|g|g|g|g|g
  · exact h m n (.inl (Prod.ext g.1 g.2))
  · obtain ⟨rfl,rfl⟩ := g
    rw [five_empty q (.inl rfl),Finset.card_empty]; rfl
  · obtain ⟨rfl,rfl⟩ := g
    rw [five_empty q (.inr rfl),Finset.card_empty]; rfl
  · exact h m n (.inr (.inl (Prod.ext g.1 g.2)))
  · exact (he (Prod.ext g.1 g.2)).elim
  · exact h m n (.inr (.inr (.inl (Prod.ext g.1 g.2))))
  · exact (hy (Prod.ext g.1 g.2)).elim
  · exact (hx (Prod.ext g.1 g.2)).elim
  · exact h m n (.inr (.inr (.inr (.inl (Prod.ext g.1 g.2)))))
  · exact (hz (Prod.ext g.1 g.2)).elim
  · exact h m n (.inr (.inr (.inr (.inr (Prod.ext g.1 g.2)))))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
