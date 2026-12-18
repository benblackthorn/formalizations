module

public import ConductorDescent.NineMotion.Middle.Verify

/-!
# The keys from index 26404 through 29593
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Search Catalogue

private theorem keys26404 : Tally (covered Listed) 156587433 156602699 504 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 26404 504))) ?_
  decide +kernel

private theorem keys26908 : Tally (covered Listed) 156602706 156653927 685 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 26908 685))) ?_
  decide +kernel

private theorem keys27593 : Tally (covered Listed) 156653929 156845211 1118 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 27593 1118))) ?_
  decide +kernel

private theorem keys28711 : Tally (covered Listed) 156845222 156912283 883 := by
  refine accepted _ _ _ (eval% ((delta% report) (delta% splitPacket) (delta% entries)
    ((delta% propose) (delta% menu) (delta% fans) 28711 883))) ?_
  decide +kernel

theorem group26404 : Tally (covered Listed) 156587433 156912283 3190 := by
  have h1 := Tally.join (k := 1189) keys26404 keys26908
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 2307) h1 keys27593
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 3190) h2 keys28711
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
