module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 66110 through 77180
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys66110 : Tally (covered Listed) 202745109 204097095 2596 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 66110 2596))) ?_
  decide +kernel

private theorem keys68706 : Tally (covered Listed) 204097105 206939494 2833 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 68706 2833))) ?_
  decide +kernel

private theorem keys71539 : Tally (covered Listed) 206939537 207967591 2678 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 71539 2678))) ?_
  decide +kernel

private theorem keys74217 : Tally (covered Listed) 207967592 218457186 2964 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 74217 2964))) ?_
  decide +kernel

theorem group66110 : Tally (covered Listed) 202745109 218457186 11071 := by
  have h1 := Tally.join (k := 5429) keys66110 keys68706
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 8107) h1 keys71539
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 11071) h2 keys74217
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
