module

public import Order25Profile00011Ticket00
public import Order25Profile00011Ticket01
public import Order25Profile00011Ticket02
public import Order25Profile00011Ticket03
public import Order25Profile00011Ticket04
public import Order25Profile00011Ticket05
public import Order25Profile00011Ticket06
public import Order25Profile00011Ticket07

/-! Assemble the checked stabilizer calculations for profile 00011. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

/-- Assemble the checked elimination certificates in stabilizer order. -/
def allChecked00011 (i : Fin 8) :
    CheckedProfileTicket Labels00011 (idx00011.symm i) (pivots00011 i) := by
  apply Classical.choice
  fin_cases i
  · exact ⟨checked00011Ticket00⟩
  · exact ⟨checked00011Ticket01⟩
  · exact ⟨checked00011Ticket02⟩
  · exact ⟨checked00011Ticket03⟩
  · exact ⟨checked00011Ticket04⟩
  · exact ⟨checked00011Ticket05⟩
  · exact ⟨checked00011Ticket06⟩
  · exact ⟨checked00011Ticket07⟩

/-- The original printed 00011 fibre, with all offsets modulo ordinary equivalence. -/
theorem ordinary00011_card :
    Nat.card (LegendrePairs.Order25.Lines.Orbit.Pointed.OrdinaryFibre (printedProfile 2)) =
      12250 :=
  ordinary00011_from_tickets allChecked00011

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
