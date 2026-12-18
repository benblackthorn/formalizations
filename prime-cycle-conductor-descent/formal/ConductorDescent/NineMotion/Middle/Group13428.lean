module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 13428 through 19136
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys13428 : Tally (covered Listed) 152405093 152655175 1201 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 13428 1201))) ?_
  decide +kernel

private theorem keys14629 : Tally (covered Listed) 152655178 153452902 1647 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 14629 1647))) ?_
  decide +kernel

private theorem keys16276 : Tally (covered Listed) 153452934 155271443 1606 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 16276 1606))) ?_
  decide +kernel

private theorem keys17882 : Tally (covered Listed) 155271446 155473494 1255 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 17882 1255))) ?_
  decide +kernel

theorem group13428 : Tally (covered Listed) 152405093 155473494 5709 := by
  have h1 := Tally.join (k := 2848) keys13428 keys14629
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 4454) h1 keys16276
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 5709) h2 keys17882
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
