module

public import RFT31PrintedUnmarkedStatement
import RFT31PrintedTwoTargetReader
import RFT31P26FullEnds

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

/-- The P26 proof is the actual closed source theorem on slot 25. -/
theorem marked_seven : Marked (7 : Target) :=
  marked_seven_of_p26
    _root_.Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26.fullEnds_started

/-- The same frozen clauses hold on targets 0 and 7, without selecting
either as the manuscript's historical designation. -/
theorem clauses_zero_and_seven : Clauses (0 : Target) ∧ Clauses (7 : Target) :=
  ⟨(clauses_iff_marked 0).2 marked_zero_readback,
    (clauses_iff_marked 7).2 marked_seven⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
