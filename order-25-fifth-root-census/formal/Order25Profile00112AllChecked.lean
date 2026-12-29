module

public import Order25Profile00112Ticket00
public import Order25Profile00112Ticket01

/-! Assemble the checked stabilizer calculations for profile 00112. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The two complete eliminations used in the stabilizer average for 00112. -/
def allChecked00112 (i : Fin 2) :
    CheckedProfileTicket Labels00112 (idx00112.symm i) (pivots00112 i) := by
  apply Classical.choice
  fin_cases i
  · exact ⟨checked00112Ticket00⟩
  · exact ⟨checked00112Ticket01⟩

theorem ordinary00112_card :
    Nat.card (LegendrePairs.Order25.Lines.Orbit.Pointed.OrdinaryFibre (printedProfile 4)) =
      39375 := ordinary00112_from_tickets allChecked00112

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
