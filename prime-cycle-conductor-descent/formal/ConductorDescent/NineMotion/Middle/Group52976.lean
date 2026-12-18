module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 52976 through 58686
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys52976 : Tally (covered Listed) 173348185 173380247 854 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 52976 854))) ?_
  decide +kernel

private theorem keys53830 : Tally (covered Listed) 173380250 173631771 1451 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 53830 1451))) ?_
  decide +kernel

private theorem keys55281 : Tally (covered Listed) 173631810 174408791 1807 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 55281 1807))) ?_
  decide +kernel

private theorem keys57088 : Tally (covered Listed) 174408793 176166231 1599 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 57088 1599))) ?_
  decide +kernel

theorem group52976 : Tally (covered Listed) 173348185 176166231 5711 := by
  have h1 := Tally.join (k := 2305) keys52976 keys53830
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 4112) h1 keys55281
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 5711) h2 keys57088
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
