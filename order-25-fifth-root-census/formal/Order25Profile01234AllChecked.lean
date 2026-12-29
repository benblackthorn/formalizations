module

public import Order25Profile01234Ticket00
public import Order25Profile01234Ticket01
public import Order25Profile01234Ticket02
public import Order25Profile01234Ticket03

/-! Assemble the checked stabilizer calculations for profile 01234. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The four complete eliminations used in the stabilizer average for 01234. -/
def allChecked01234 (i : Fin 4) :
    CheckedProfileTicket Labels01234 (idx01234.symm i) (pivots01234 i) := by
  apply Classical.choice
  fin_cases i
  · exact ⟨checked01234Ticket00⟩
  · exact ⟨checked01234Ticket01⟩
  · exact ⟨checked01234Ticket02⟩
  · exact ⟨checked01234Ticket03⟩

theorem ordinary01234_card :
    Nat.card (LegendrePairs.Order25.Lines.Orbit.Pointed.OrdinaryFibre (printedProfile 8)) =
      19700 := ordinary01234_from_tickets allChecked01234

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
