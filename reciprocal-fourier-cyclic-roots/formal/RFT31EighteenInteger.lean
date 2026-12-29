module

public import RFT31EighteenResult
public import RFT31Mod60Lists

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60

variable {B : Inventory} {ζ : ℂ}

/-- Bijection matching eighteen selected inputs to targets by direct moves. -/
@[expose] def eighteenMoves (B : Inventory) : Prop :=
  ∃ e : Blocks ≃ Target, e (.inl 0) = B.opposite ∧
    ∀ k, direct (input B (pick k)) (B.target (e k))

theorem integerTable (hζ : IsPrimitiveRoot ζ 60) (B : Inventory) :
    eighteenMoves B ↔ compressedRead (asList (display ζ B)) (ζ ^ 12) := by
  constructor
  · rintro ⟨e,he,h⟩
    refine ⟨e,he,fun k => ?_⟩
    rw [resource]
    exact (direct_iff hζ _ (B.target (e k))).mp (h k)
  · rintro ⟨e,he,h⟩
    refine ⟨e,he,fun k => ?_⟩
    apply (direct_iff hζ _ _).mpr
    rw [← resource]
    exact h k

theorem integerApart (hζ : IsPrimitiveRoot ζ 60) (ht : ∀ j, Mod60.narrow (B.target j)) :
    apart (asList (display ζ B)) ↔ ∀ i j, direct (B.target i) (B.target j) → i = j := by
  constructor
  · intro h i j he
    exact h i j ((complete hζ (ht i) (ht j)).mp he)
  · intro h i j he
    exact h i j ((complete hζ (ht i) (ht j)).mpr he)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen
