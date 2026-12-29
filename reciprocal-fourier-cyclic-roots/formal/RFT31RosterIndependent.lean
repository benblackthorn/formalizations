module

public import RFT31RosterStatement
public import RFT31WholeResult
public import RFT31NamedResult
public import RFT31MotionResult
public import RFT31NormalizeResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {D : Lists} {ω t : ℂ}

/-- No premise about the missing six presentations or the orbit mapping. -/
theorem unconditioned : independent :=
  ⟨Ternary.all_ternary.1,NamedNine.finiteNamedNinth,normalized29,authorizedImages⟩

theorem members {F : Presentation} (hw : IsPrimitiveRoot ω 26)
    (h : atPresentation F ω) : allMembers F ω :=
  ⟨h,fun _ hG => byTracking hw h hG⟩

theorem opposite {F : Presentation} (hw : IsPrimitiveRoot ω 26)
    (h : ∀ t, IsOfFinOrder t → fullEnds ω (F t)) : oppositeMembers F ω :=
  ⟨h,fun _ hG => allTracked hw h hG⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster
