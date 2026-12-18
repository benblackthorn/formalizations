module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 87883 through 97635
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys87883 : Tally (covered Listed) 223434345 223683911 2435 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 87883 2435))) ?_
  decide +kernel

private theorem keys90318 : Tally (covered Listed) 223683912 223761762 2110 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 90318 2110))) ?_
  decide +kernel

private theorem keys92428 : Tally (covered Listed) 223761764 224418325 2566 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 92428 2566))) ?_
  decide +kernel

private theorem keys94994 : Tally (covered Listed) 224418325 224941378 2642 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 94994 2642))) ?_
  decide +kernel

theorem group87883 : Tally (covered Listed) 223434345 224941378 9753 := by
  have h1 := Tally.join (k := 4545) keys87883 keys90318
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 7111) h1 keys92428
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 9753) h2 keys94994
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
