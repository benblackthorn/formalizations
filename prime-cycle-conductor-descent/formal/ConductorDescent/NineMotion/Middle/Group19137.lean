module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 19137 through 23437
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys19137 : Tally (covered Listed) 155473494 155542871 963 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 19137 963))) ?_
  decide +kernel

private theorem keys20100 : Tally (covered Listed) 155542873 155796819 1200 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 20100 1200))) ?_
  decide +kernel

private theorem keys21300 : Tally (covered Listed) 155796822 156263767 1218 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 21300 1218))) ?_
  decide +kernel

private theorem keys22518 : Tally (covered Listed) 156263769 156329287 920 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 22518 920))) ?_
  decide +kernel

theorem group19137 : Tally (covered Listed) 155473494 156329287 4301 := by
  have h1 := Tally.join (k := 2163) keys19137 keys20100
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 3381) h1 keys21300
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 4301) h2 keys22518
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
