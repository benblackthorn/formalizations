module

public import ConductorDescent.NineMotion.Middle.Pages

/-!
# The keys removed on pages 45 through 53
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan.Pages

theorem batch45 : Tally removed (start 45) (finish 53) 518992 := by
  have h45 : checked 45 58575 := by decide +kernel
  have h46 : checked 46 58312 := by decide +kernel
  have h47 : checked 47 58929 := by decide +kernel
  have h48 : checked 48 56629 := by decide +kernel
  have h49 : checked 49 55421 := by decide +kernel
  have h50 : checked 50 58469 := by decide +kernel
  have h51 : checked 51 57583 := by decide +kernel
  have h52 : checked 52 56653 := by decide +kernel
  have h53 : checked 53 58421 := by decide +kernel
  have t45 := tally h45
  have t46 := Tally.join (k := 116887) t45 (tally h46)
    (by decide) (by decide) (by decide) (by decide)
  have t47 := Tally.join (k := 175816) t46 (tally h47)
    (by decide) (by decide) (by decide) (by decide)
  have t48 := Tally.join (k := 232445) t47 (tally h48)
    (by decide) (by decide) (by decide) (by decide)
  have t49 := Tally.join (k := 287866) t48 (tally h49)
    (by decide) (by decide) (by decide) (by decide)
  have t50 := Tally.join (k := 346335) t49 (tally h50)
    (by decide) (by decide) (by decide) (by decide)
  have t51 := Tally.join (k := 403918) t50 (tally h51)
    (by decide) (by decide) (by decide) (by decide)
  have t52 := Tally.join (k := 460571) t51 (tally h52)
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 518992) t52 (tally h53)
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Scan.Pages
