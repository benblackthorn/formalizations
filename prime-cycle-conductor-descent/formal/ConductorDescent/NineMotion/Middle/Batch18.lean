module

public import ConductorDescent.NineMotion.Middle.Pages

/-!
# The keys removed on pages 18 through 26
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan.Pages

theorem batch18 : Tally removed (start 18) (finish 26) 511513 := by
  have h18 : checked 18 58067 := by decide +kernel
  have h19 : checked 19 56871 := by decide +kernel
  have h20 : checked 20 58164 := by decide +kernel
  have h21 : checked 21 56758 := by decide +kernel
  have h22 : checked 22 53860 := by decide +kernel
  have h23 : checked 23 56192 := by decide +kernel
  have h24 : checked 24 58237 := by decide +kernel
  have h25 : checked 25 56097 := by decide +kernel
  have h26 : checked 26 57267 := by decide +kernel
  have t18 := tally h18
  have t19 := Tally.join (k := 114938) t18 (tally h19)
    (by decide) (by decide) (by decide) (by decide)
  have t20 := Tally.join (k := 173102) t19 (tally h20)
    (by decide) (by decide) (by decide) (by decide)
  have t21 := Tally.join (k := 229860) t20 (tally h21)
    (by decide) (by decide) (by decide) (by decide)
  have t22 := Tally.join (k := 283720) t21 (tally h22)
    (by decide) (by decide) (by decide) (by decide)
  have t23 := Tally.join (k := 339912) t22 (tally h23)
    (by decide) (by decide) (by decide) (by decide)
  have t24 := Tally.join (k := 398149) t23 (tally h24)
    (by decide) (by decide) (by decide) (by decide)
  have t25 := Tally.join (k := 454246) t24 (tally h25)
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 511513) t25 (tally h26)
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Scan.Pages
