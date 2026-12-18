module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 39796 through 46127
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys39796 : Tally (covered Listed) 160803398 161104939 1446 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 39796 1446))) ?_
  decide +kernel

private theorem keys41242 : Tally (covered Listed) 161104982 161829003 1532 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 41242 1532))) ?_
  decide +kernel

private theorem keys42774 : Tally (covered Listed) 161829014 162153627 1293 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 42774 1293))) ?_
  decide +kernel

private theorem keys44067 : Tally (covered Listed) 162153642 169149035 2061 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 44067 2061))) ?_
  decide +kernel

theorem group39796 : Tally (covered Listed) 160803398 169149035 6332 := by
  have h1 := Tally.join (k := 2978) keys39796 keys41242
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 4271) h1 keys42774
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 6332) h2 keys44067
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
