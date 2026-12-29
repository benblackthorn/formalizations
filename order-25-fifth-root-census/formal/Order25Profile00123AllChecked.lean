module

public import Order25Profile00123Ticket00
public import Order25Profile00123Ticket01

/-! Assemble the checked stabilizer calculations for profile 00123. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The two complete eliminations used in the stabilizer average for 00123. -/
def allChecked00123 (i : Fin 2) :
    CheckedProfileTicket Labels00123 (idx00123.symm i) (pivots00123 i) := by
  apply Classical.choice
  fin_cases i
  · exact ⟨checked00123Ticket00⟩
  · exact ⟨checked00123Ticket01⟩

theorem ordinary00123_card :
    Nat.card (LegendrePairs.Order25.Lines.Orbit.Pointed.OrdinaryFibre (printedProfile 6)) =
      39375 := ordinary00123_from_tickets allChecked00123

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
