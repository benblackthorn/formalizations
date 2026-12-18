module

public import ConductorDescent.NineMotion.Middle.Pages

/-!
# The keys removed on pages 36 through 44
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan.Pages

theorem batch36 : Tally removed (start 36) (finish 44) 502919 := by
  have h36 : checked 36 57312 := by decide +kernel
  have h37 : checked 37 55383 := by decide +kernel
  have h38 : checked 38 57708 := by decide +kernel
  have h39 : checked 39 55341 := by decide +kernel
  have h40 : checked 40 51153 := by decide +kernel
  have h41 : checked 41 55537 := by decide +kernel
  have h42 : checked 42 57697 := by decide +kernel
  have h43 : checked 43 55414 := by decide +kernel
  have h44 : checked 44 57374 := by decide +kernel
  have t36 := tally h36
  have t37 := Tally.join (k := 112695) t36 (tally h37)
    (by decide) (by decide) (by decide) (by decide)
  have t38 := Tally.join (k := 170403) t37 (tally h38)
    (by decide) (by decide) (by decide) (by decide)
  have t39 := Tally.join (k := 225744) t38 (tally h39)
    (by decide) (by decide) (by decide) (by decide)
  have t40 := Tally.join (k := 276897) t39 (tally h40)
    (by decide) (by decide) (by decide) (by decide)
  have t41 := Tally.join (k := 332434) t40 (tally h41)
    (by decide) (by decide) (by decide) (by decide)
  have t42 := Tally.join (k := 390131) t41 (tally h42)
    (by decide) (by decide) (by decide) (by decide)
  have t43 := Tally.join (k := 445545) t42 (tally h43)
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 502919) t43 (tally h44)
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Scan.Pages
