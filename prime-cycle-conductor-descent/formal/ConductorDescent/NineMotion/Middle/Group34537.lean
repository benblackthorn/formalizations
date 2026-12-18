module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 34537 through 39795
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys34537 : Tally (covered Listed) 157980009 159930711 1788 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 34537 1788))) ?_
  decide +kernel

private theorem keys36325 : Tally (covered Listed) 159930713 160698791 1594 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 36325 1594))) ?_
  decide +kernel

private theorem keys37919 : Tally (covered Listed) 160698793 160770311 1076 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 37919 1076))) ?_
  decide +kernel

private theorem keys38995 : Tally (covered Listed) 160770313 160803351 801 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 38995 801))) ?_
  decide +kernel

theorem group34537 : Tally (covered Listed) 157980009 160803351 5259 := by
  have h1 := Tally.join (k := 3382) keys34537 keys36325
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 4458) h1 keys37919
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 5259) h2 keys38995
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
