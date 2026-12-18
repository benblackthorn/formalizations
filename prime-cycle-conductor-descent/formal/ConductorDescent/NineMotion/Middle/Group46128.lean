module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 46128 through 52975
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys46128 : Tally (covered Listed) 169149525 170280275 1942 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 46128 1942))) ?_
  decide +kernel

private theorem keys48070 : Tally (covered Listed) 170280278 172327191 1744 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 48070 1744))) ?_
  decide +kernel

private theorem keys49814 : Tally (covered Listed) 172327194 173105499 1710 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 49814 1710))) ?_
  decide +kernel

private theorem keys51524 : Tally (covered Listed) 173105538 173348183 1452 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 51524 1452))) ?_
  decide +kernel

theorem group46128 : Tally (covered Listed) 169149525 173348183 6848 := by
  have h1 := Tally.join (k := 3686) keys46128 keys48070
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 5396) h1 keys49814
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 6848) h2 keys51524
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
