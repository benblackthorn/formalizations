module

public import ConductorDescent.Interval.EchoBatch
public import ConductorDescent.Interval.EchoProfiles

/-!
# Equal grade rows, population pair 8

Check the lookup tables and then partition the list of
normalized sums into 5 successive intervals.
-/

public section

namespace ConductorDescent.Interval.Echo

private def data := lists profiles[7].1 profiles[7].2

private theorem tables : ready data = true := by decide +kernel

private theorem part0 :
    (((totals.drop 0).take 24).all (excluded data)) = true := by decide +kernel

private theorem part1 :
    (((totals.drop 24).take 24).all (excluded data)) = true := by decide +kernel

private theorem part2 :
    (((totals.drop 48).take 24).all (excluded data)) = true := by decide +kernel

private theorem part3 :
    (((totals.drop 72).take 24).all (excluded data)) = true := by decide +kernel

private theorem part4 :
    ((totals.drop 96).all (excluded data)) = true := by decide +kernel

theorem caseEight : test profiles[7] = true := by
  have h := combine (f := excluded data) (i := 0) (n := 24) part0
    (combine (f := excluded data) (i := 24) (n := 24) part1
    (combine (f := excluded data) (i := 48) (n := 24) part2
    (combine (f := excluded data) (i := 72) (n := 24) part3
    (part4))))
  rw [List.drop_zero] at h
  exact done (p := profiles[7]) tables h

end ConductorDescent.Interval.Echo
