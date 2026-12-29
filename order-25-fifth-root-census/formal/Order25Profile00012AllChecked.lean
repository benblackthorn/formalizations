module

public import Order25Profile00012Ticket00
public import Order25Profile00012Ticket01

/-! Assemble the checked stabilizer calculations for profile 00012. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

/-- Combine the two elimination certificates for the stabilizer of 00012. -/
def allChecked00012 (i : Fin 2) :
    CheckedProfileTicket Labels00012 (stableIndex00012.symm i) (pivots00012 i) := by
  apply Classical.choice
  fin_cases i
  · exact ⟨checked00012Ticket00⟩
  · exact ⟨checked00012Ticket01⟩

/-- The original 00012 profile's ordinary classes at all offsets. -/
theorem ordinary00012_card :
    Nat.card (LegendrePairs.Order25.Lines.Orbit.Pointed.OrdinaryFibre (printedProfile 3)) =
      39375 :=
  ordinary00012_from_tickets allChecked00012

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
