module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 1 through 8186
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys1 : Tally (covered Listed) 134482602 139613451 1988 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 1 1988))) ?_
  decide +kernel

private theorem keys1989 : Tally (covered Listed) 139613466 140873835 1996 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 1989 1996))) ?_
  decide +kernel

private theorem keys3985 : Tally (covered Listed) 140873994 144003435 2167 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 3985 2167))) ?_
  decide +kernel

private theorem keys6152 : Tally (covered Listed) 144003466 151061851 2035 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 6152 2035))) ?_
  decide +kernel

theorem group1 : Tally (covered Listed) 134482602 151061851 8186 := by
  have h1 := Tally.join (k := 3984) keys1 keys1989
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 6151) h1 keys3985
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 8186) h2 keys6152
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
