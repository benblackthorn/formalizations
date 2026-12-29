module

public import Order25Profile00121Ticket00
public import Order25Profile00121Ticket01
public import Order25Profile00121Ticket02
public import Order25Profile00121Ticket03

/-! Assemble the checked stabilizer calculations for profile 00121. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The four complete eliminations used in the stabilizer average for 00121. -/
def allChecked00121 (i : Fin 4) :
    CheckedProfileTicket Labels00121 (idx00121.symm i) (pivots00121 i) := by
  apply Classical.choice
  fin_cases i
  · exact ⟨checked00121Ticket00⟩
  · exact ⟨checked00121Ticket01⟩
  · exact ⟨checked00121Ticket02⟩
  · exact ⟨checked00121Ticket03⟩

theorem ordinary00121_card :
    Nat.card (LegendrePairs.Order25.Lines.Orbit.Pointed.OrdinaryFibre (printedProfile 5)) =
      20375 := ordinary00121_from_tickets allChecked00121

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
