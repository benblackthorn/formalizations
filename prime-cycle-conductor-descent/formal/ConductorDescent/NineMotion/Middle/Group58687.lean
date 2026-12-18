module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 58687 through 66109
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys58687 : Tally (covered Listed) 176166234 177498507 1869 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 58687 1869))) ?_
  decide +kernel

private theorem keys60556 : Tally (covered Listed) 177498514 177816619 1410 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 60556 1410))) ?_
  decide +kernel

private theorem keys61966 : Tally (covered Listed) 177816662 178848875 1807 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 61966 1807))) ?_
  decide +kernel

private theorem keys63773 : Tally (covered Listed) 178848938 202745095 2337 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 63773 2337))) ?_
  decide +kernel

theorem group58687 : Tally (covered Listed) 176166234 202745095 7423 := by
  have h1 := Tally.join (k := 3279) keys58687 keys60556
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 5086) h1 keys61966
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 7423) h2 keys63773
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
