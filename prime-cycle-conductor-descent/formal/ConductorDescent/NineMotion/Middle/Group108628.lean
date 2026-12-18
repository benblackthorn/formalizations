module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 108628 through 117494
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys108628 : Tally (covered Listed) 239735849 240544166 2783 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 108628 2783))) ?_
  decide +kernel

private theorem keys111411 : Tally (covered Listed) 240549974 243695762 2810 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 111411 2810))) ?_
  decide +kernel

private theorem keys114221 : Tally (covered Listed) 243695765 244978725 2573 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 114221 2573))) ?_
  decide +kernel

private theorem keys116794 : Tally (covered Listed) 244978725 246044071 701 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 116794 701))) ?_
  decide +kernel

theorem group108628 : Tally (covered Listed) 239735849 246044071 8867 := by
  have h1 := Tally.join (k := 5593) keys108628 keys111411
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 8166) h1 keys114221
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 8867) h2 keys116794
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
