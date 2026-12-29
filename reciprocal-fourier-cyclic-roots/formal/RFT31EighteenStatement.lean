module

public import RFT31SignedActionSelector

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

/-- Assign each origin to its starting block or individual extra block. -/
abbrev block : Origin → Blocks
  | .inl i => .inl (part i)
  | .inr j => .inr j

/-- Select the leader of a starting block or the corresponding extra input. -/
abbrev pick : Blocks → Origin
  | .inl k => .inl (leader k)
  | .inr j => .inr j

/-- Distinct target labels represent inequivalent functions under
the same parameter and frame comparison as the old image gate. -/
@[expose] def apart (D : Lists) : Prop :=
  ∀ j k, tracked (D.circle j) (D.circle k) → j = k

/-- Surjective tracking map that respects the distinguished origin. -/
@[expose] def faithful (D : Lists) (f : Origin → Target) : Prop :=
  Function.Surjective f ∧ f (.inl 16) = D.opposite ∧
    ∀ i, tracked (supplied D i) (D.circle (f i))

/-- Bijection of blocks to targets tracking the selected presentations. -/
@[expose] def compressed (D : Lists) : Prop :=
  ∃ e : Blocks ≃ Target, e (.inl 0) = D.opposite ∧
    ∀ k, tracked (supplied D (pick k)) (D.circle (e k))

/-- Bijection matching one reading per selected presentation to the corresponding target. -/
@[expose] def compressedRead (D : Lists) (z : ℂ) : Prop :=
  ∃ e : Blocks ≃ Target, e (.inl 0) = D.opposite ∧
    ∀ k, oneRead z (supplied D (pick k)) (D.circle (e k))

/-- These are the pre-existing grouped support guards, not a newly
postulated condition on the number of mates. -/
@[expose] def directChecks (D : Lists) : Prop := ∀ j, Further.guards (D.further j)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen
