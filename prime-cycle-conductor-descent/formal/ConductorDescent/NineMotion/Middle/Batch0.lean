module

public import ConductorDescent.NineMotion.Middle.Pages

/-!
# The keys removed on pages 0 through 8
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan.Pages

theorem batch0 : Tally removed (start 0) (finish 8) 523583 := by
  have h0 : checked 0 59039 := by decide +kernel
  have h1 : checked 1 58897 := by decide +kernel
  have h2 : checked 2 59011 := by decide +kernel
  have h3 : checked 3 57793 := by decide +kernel
  have h4 : checked 4 57030 := by decide +kernel
  have h5 : checked 5 58126 := by decide +kernel
  have h6 : checked 6 58220 := by decide +kernel
  have h7 : checked 7 57181 := by decide +kernel
  have h8 : checked 8 58286 := by decide +kernel
  have t0 := tally h0
  have t1 := Tally.join (k := 117936) t0 (tally h1)
    (by decide) (by decide) (by decide) (by decide)
  have t2 := Tally.join (k := 176947) t1 (tally h2)
    (by decide) (by decide) (by decide) (by decide)
  have t3 := Tally.join (k := 234740) t2 (tally h3)
    (by decide) (by decide) (by decide) (by decide)
  have t4 := Tally.join (k := 291770) t3 (tally h4)
    (by decide) (by decide) (by decide) (by decide)
  have t5 := Tally.join (k := 349896) t4 (tally h5)
    (by decide) (by decide) (by decide) (by decide)
  have t6 := Tally.join (k := 408116) t5 (tally h6)
    (by decide) (by decide) (by decide) (by decide)
  have t7 := Tally.join (k := 465297) t6 (tally h7)
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 523583) t7 (tally h8)
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Scan.Pages
