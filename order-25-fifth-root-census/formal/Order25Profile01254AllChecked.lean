module

public import Order25Profile01254Ticket00
public import Order25Profile01254Ticket01
public import Order25Profile01254Ticket02
public import Order25Profile01254Ticket03
public import Order25Profile01254Ticket04
public import Order25Profile01254Ticket05
public import Order25Profile01254Ticket06
public import Order25Profile01254Ticket07
public import Order25Profile01254Ticket08
public import Order25Profile01254Ticket09
public import Order25Profile01254Ticket10
public import Order25Profile01254Ticket11
public import Order25Profile01254Ticket12
public import Order25Profile01254Ticket13
public import Order25Profile01254Ticket14
public import Order25Profile01254Ticket15
public import Order25Profile01254Ticket16
public import Order25Profile01254Ticket17
public import Order25Profile01254Ticket18
public import Order25Profile01254Ticket19

/-! Assemble the checked stabilizer calculations for profile 01254. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The twenty complete eliminations used in the stabilizer average for 01254. -/
def allChecked01254 (i : Fin 20) :
    CheckedProfileTicket Labels01254 (idx01254.symm i) (pivots01254 i) := by
  apply Classical.choice
  fin_cases i
  · exact ⟨checked01254Ticket00⟩
  · exact ⟨checked01254Ticket01⟩
  · exact ⟨checked01254Ticket02⟩
  · exact ⟨checked01254Ticket03⟩
  · exact ⟨checked01254Ticket04⟩
  · exact ⟨checked01254Ticket05⟩
  · exact ⟨checked01254Ticket06⟩
  · exact ⟨checked01254Ticket07⟩
  · exact ⟨checked01254Ticket08⟩
  · exact ⟨checked01254Ticket09⟩
  · exact ⟨checked01254Ticket10⟩
  · exact ⟨checked01254Ticket11⟩
  · exact ⟨checked01254Ticket12⟩
  · exact ⟨checked01254Ticket13⟩
  · exact ⟨checked01254Ticket14⟩
  · exact ⟨checked01254Ticket15⟩
  · exact ⟨checked01254Ticket16⟩
  · exact ⟨checked01254Ticket17⟩
  · exact ⟨checked01254Ticket18⟩
  · exact ⟨checked01254Ticket19⟩

theorem ordinary01254_card :
    Nat.card (LegendrePairs.Order25.Lines.Orbit.Pointed.OrdinaryFibre (printedProfile 9)) =
      4080 := ordinary01254_from_tickets allChecked01254

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
