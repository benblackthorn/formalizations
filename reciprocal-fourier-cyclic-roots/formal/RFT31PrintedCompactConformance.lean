module

public import RFT31PrintedCompactStatement
import RFT31PrintedListedConformance
import RFT31CompactLiteralEquivalence

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open RFT31.OriginalTernaryPremises.CompactLiteralRoster (compact_roster_eq)

/-- Transfer the original literal-row proposition through the explicit whole-roster equality. -/
theorem printed_compact_conforms : PrintedCompactClauses := by
  obtain ⟨hl, hrest⟩ := printed_listed_conforms
  have hcompact : CompactLiteralRosterFinite := by
    intro ξ hc hu i side
    let P (r : RFT31.OriginalTernaryPremises.Row) : Prop :=
      letI : NeZero r.n := ⟨r.nonzero⟩
      (candidates (RFT31.OriginalTernaryPremises.decoded r ξ side)).Finite
    exact (congrArg P (congrFun compact_roster_eq i)).mpr (hl ξ hc hu i side)
  exact ⟨hcompact, hrest⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
