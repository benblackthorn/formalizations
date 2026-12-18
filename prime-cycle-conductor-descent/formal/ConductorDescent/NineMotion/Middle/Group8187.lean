module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 8187 through 13427
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys8187 : Tally (covered Listed) 151061861 151344459 1417 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 8187 1417))) ?_
  decide +kernel

private theorem keys9604 : Tally (covered Listed) 151344466 152062299 1361 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 9604 1361))) ?_
  decide +kernel

private theorem keys10965 : Tally (covered Listed) 152062310 152331687 1517 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 10965 1517))) ?_
  decide +kernel

private theorem keys12482 : Tally (covered Listed) 152331690 152405091 946 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 12482 946))) ?_
  decide +kernel

theorem group8187 : Tally (covered Listed) 151061861 152405091 5241 := by
  have h1 := Tally.join (k := 2778) keys8187 keys9604
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 4295) h1 keys10965
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 5241) h2 keys12482
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
