module

public import Order25Profile00001CheckedRoster
public import Order25Profile00001Ticket00
public import Order25Profile00001Ticket01
public import Order25Profile00001Ticket02
public import Order25Profile00001Ticket03
public import Order25Profile00001Ticket04
public import Order25Profile00001Ticket05
public import Order25Profile00001Ticket06
public import Order25Profile00001Ticket07
public import Order25Profile00001Ticket08
public import Order25Profile00001Ticket09
public import Order25Profile00001Ticket10
public import Order25Profile00001Ticket11
public import Order25Profile00001Ticket12
public import Order25Profile00001Ticket13
public import Order25Profile00001Ticket14
public import Order25Profile00001Ticket15

/-! Assemble the checked stabilizer calculations for profile 00001. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

/-- Exact checked-ticket source witnesses. No rank or mass is supplied here. -/
def allChecked00001 (i : Fin 16) : CheckedPivot00001 i := by
  refine Classical.choice ?_
  fin_cases i <;> apply Nonempty.intro
  · exact ⟨identity00001, identity00001_address, identity00001_checked⟩
  · exact ⟨ticket01Profile00001, ticket01_00001_address, ticket01_00001_checked⟩
  · exact ⟨ticket02Profile00001, ticket02_00001_address, ticket02_00001_checked⟩
  · exact ⟨ticket03Profile00001, ticket03_00001_address, ticket03_00001_checked⟩
  · exact ⟨ticket04Profile00001, ticket04_00001_address, ticket04_00001_checked⟩
  · exact ⟨ticket05Profile00001, ticket05_00001_address, ticket05_00001_checked⟩
  · exact ⟨ticket06Profile00001, ticket06_00001_address, ticket06_00001_checked⟩
  · exact ⟨ticket07Profile00001, ticket07_00001_address, ticket07_00001_checked⟩
  · exact ⟨ticket08Profile00001, ticket08_00001_address, ticket08_00001_checked⟩
  · exact ⟨ticket09Profile00001, ticket09_00001_address, ticket09_00001_checked⟩
  · exact ⟨ticket10Profile00001, ticket10_00001_address, ticket10_00001_checked⟩
  · exact ⟨ticket11Profile00001, ticket11_00001_address, ticket11_00001_checked⟩
  · exact ⟨ticket12Profile00001, ticket12_00001_address, ticket12_00001_checked⟩
  · exact ⟨ticket13Profile00001, ticket13_00001_address, ticket13_00001_checked⟩
  · exact ⟨ticket14Profile00001, ticket14_00001_address, ticket14_00001_checked⟩
  · exact ⟨ticket15Profile00001, ticket15_00001_address, ticket15_00001_checked⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
