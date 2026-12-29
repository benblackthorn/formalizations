module

public import RFT31EighteenCompress
import RFT31RosterResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {D : Lists} {z : ℂ}

/-- Eighteen exact comparisons suffice for the original all-torsion
conclusion and the full opposite-phase assertion. No extra guards. -/
theorem compressedTorsion (hz : IsPrimitiveRoot z 5) (hs : sampleGate D)
    (ht : ∀ j, short (D.circle j)) (hc : compressedRead D z) :
    allTorsion D ∧ ∀ ω : ℂ, IsPrimitiveRoot ω 26 → oppositeMembers (D.circle D.opposite) ω := by
  have hi := expand hs ((finiteTable hz hs ht).mp hc)
  exact ⟨torsionAfterMap hs hi,fun _ hw => distinguished hs hi hw⟩

/-- The sufficient direction requires no independent inequality of
two targets. Surjectivity and the actual named comparisons enter instead. -/
theorem compressedFull (hz : IsPrimitiveRoot z 5) (hs : sampleGate D)
    (ht : ∀ j, short (D.circle j)) (hc : compressedRead D z) (hg : directChecks D) :
    conclusion D :=
  fixedShore _ ⟨hs,expand hs ((finiteTable hz hs ht).mp hc),fun j => Or.inl (hg j)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen
