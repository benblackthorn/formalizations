module

public import ConductorDescent.NineMotion.Middle.Pages

/-!
# The keys removed on pages 27 through 35
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan.Pages

theorem batch27 : Tally removed (start 27) (finish 35) 519147 := by
  have h27 : checked 27 58393 := by decide +kernel
  have h28 : checked 28 56679 := by decide +kernel
  have h29 : checked 29 57575 := by decide +kernel
  have h30 : checked 30 58427 := by decide +kernel
  have h31 : checked 31 55641 := by decide +kernel
  have h32 : checked 32 56592 := by decide +kernel
  have h33 : checked 33 58932 := by decide +kernel
  have h34 : checked 34 58286 := by decide +kernel
  have h35 : checked 35 58622 := by decide +kernel
  have t27 := tally h27
  have t28 := Tally.join (k := 115072) t27 (tally h28)
    (by decide) (by decide) (by decide) (by decide)
  have t29 := Tally.join (k := 172647) t28 (tally h29)
    (by decide) (by decide) (by decide) (by decide)
  have t30 := Tally.join (k := 231074) t29 (tally h30)
    (by decide) (by decide) (by decide) (by decide)
  have t31 := Tally.join (k := 286715) t30 (tally h31)
    (by decide) (by decide) (by decide) (by decide)
  have t32 := Tally.join (k := 343307) t31 (tally h32)
    (by decide) (by decide) (by decide) (by decide)
  have t33 := Tally.join (k := 402239) t32 (tally h33)
    (by decide) (by decide) (by decide) (by decide)
  have t34 := Tally.join (k := 460525) t33 (tally h34)
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 519147) t34 (tally h35)
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Scan.Pages
