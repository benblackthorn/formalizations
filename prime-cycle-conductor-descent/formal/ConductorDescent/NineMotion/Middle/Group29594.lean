module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 29594 through 34536
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys29594 : Tally (covered Listed) 156913670 157549931 1521 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 29594 1521))) ?_
  decide +kernel

private theorem keys31115 : Tally (covered Listed) 157549974 157632583 1109 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 31115 1109))) ?_
  decide +kernel

private theorem keys32224 : Tally (covered Listed) 157632586 157713707 990 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 32224 990))) ?_
  decide +kernel

private theorem keys33214 : Tally (covered Listed) 157713746 157980007 1323 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 33214 1323))) ?_
  decide +kernel

theorem group29594 : Tally (covered Listed) 156913670 157980007 4943 := by
  have h1 := Tally.join (k := 2630) keys29594 keys31115
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 3620) h1 keys32224
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 4943) h2 keys33214
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
