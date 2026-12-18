module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 23438 through 26403
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys23438 : Tally (covered Listed) 156329290 156509587 1228 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 23438 1228))) ?_
  decide +kernel

private theorem keys24666 : Tally (covered Listed) 156509589 156566539 867 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 24666 867))) ?_
  decide +kernel

private theorem keys25533 : Tally (covered Listed) 156566550 156583255 634 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 25533 634))) ?_
  decide +kernel

private theorem keys26167 : Tally (covered Listed) 156583257 156587431 237 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 26167 237))) ?_
  decide +kernel

theorem group23438 : Tally (covered Listed) 156329290 156587431 2966 := by
  have h1 := Tally.join (k := 2095) keys23438 keys24666
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 2729) h1 keys25533
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 2966) h2 keys26167
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
