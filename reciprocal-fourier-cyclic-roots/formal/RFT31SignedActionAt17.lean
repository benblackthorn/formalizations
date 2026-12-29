module

public import RFT31SignedActionCell

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

/-- P1 to P17, both labelled shores using the same original turn. -/
theorem at17 : accepted 16 := by
  apply accepted_of_cells
  intro b a
  cases b <;> fin_cases a <;> decide

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action
