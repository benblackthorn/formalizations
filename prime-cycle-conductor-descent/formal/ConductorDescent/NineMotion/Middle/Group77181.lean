module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 77181 through 87882
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys77181 : Tally (covered Listed) 218457189 219517330 2700 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 77181 2700))) ?_
  decide +kernel

private theorem keys79881 : Tally (covered Listed) 219517330 220550738 2696 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 79881 2696))) ?_
  decide +kernel

private theorem keys82577 : Tally (covered Listed) 220550740 222663254 2692 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 82577 2692))) ?_
  decide +kernel

private theorem keys85269 : Tally (covered Listed) 222663254 223434345 2614 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 85269 2614))) ?_
  decide +kernel

theorem group77181 : Tally (covered Listed) 218457189 223434345 10702 := by
  have h1 := Tally.join (k := 5396) keys77181 keys79881
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 8088) h1 keys82577
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 10702) h2 keys85269
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
