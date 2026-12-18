module

public import ConductorDescent.NineMotion.Middle.Pages

/-!
# The keys removed on pages 9 through 17
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan.Pages

theorem batch9 : Tally removed (start 9) (finish 17) 494998 := by
  have h9 : checked 9 56126 := by decide +kernel
  have h10 : checked 10 54493 := by decide +kernel
  have h11 : checked 11 57227 := by decide +kernel
  have h12 : checked 12 54277 := by decide +kernel
  have h13 : checked 13 50902 := by decide +kernel
  have h14 : checked 14 54521 := by decide +kernel
  have h15 : checked 15 57049 := by decide +kernel
  have h16 : checked 16 54146 := by decide +kernel
  have h17 : checked 17 56257 := by decide +kernel
  have t9 := tally h9
  have t10 := Tally.join (k := 110619) t9 (tally h10)
    (by decide) (by decide) (by decide) (by decide)
  have t11 := Tally.join (k := 167846) t10 (tally h11)
    (by decide) (by decide) (by decide) (by decide)
  have t12 := Tally.join (k := 222123) t11 (tally h12)
    (by decide) (by decide) (by decide) (by decide)
  have t13 := Tally.join (k := 273025) t12 (tally h13)
    (by decide) (by decide) (by decide) (by decide)
  have t14 := Tally.join (k := 327546) t13 (tally h14)
    (by decide) (by decide) (by decide) (by decide)
  have t15 := Tally.join (k := 384595) t14 (tally h15)
    (by decide) (by decide) (by decide) (by decide)
  have t16 := Tally.join (k := 438741) t15 (tally h16)
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 494998) t16 (tally h17)
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Scan.Pages
