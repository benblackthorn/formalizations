module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 97636 through 108627
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys97636 : Tally (covered Listed) 224941381 227629381 2743 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 97636 2743))) ?_
  decide +kernel

private theorem keys100379 : Tally (covered Listed) 227629381 227972755 2662 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 100379 2662))) ?_
  decide +kernel

private theorem keys103041 : Tally (covered Listed) 227972757 236345381 2893 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 103041 2893))) ?_
  decide +kernel

private theorem keys105934 : Tally (covered Listed) 236345413 239735846 2694 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 105934 2694))) ?_
  decide +kernel

theorem group97636 : Tally (covered Listed) 224941381 239735846 10992 := by
  have h1 := Tally.join (k := 5405) keys97636 keys100379
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 8298) h1 keys103041
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 10992) h2 keys105934
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
