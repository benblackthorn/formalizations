module

public import ConductorDescent.Interval.EchoBatch
public import ConductorDescent.Interval.EchoProfiles

/-!
# Equal grade rows, population pair 3

Check the lookup tables and then partition the list of
normalized sums into 8 successive intervals.
-/

public section

namespace ConductorDescent.Interval.Echo

private def data := lists profiles[2].1 profiles[2].2

private theorem tables : ready data = true := by decide +kernel

private theorem part0 :
    (((totals.drop 0).take 14).all (excluded data)) = true := by decide +kernel

private theorem part1 :
    (((totals.drop 14).take 14).all (excluded data)) = true := by decide +kernel

private theorem part2 :
    (((totals.drop 28).take 14).all (excluded data)) = true := by decide +kernel

private theorem part3 :
    (((totals.drop 42).take 14).all (excluded data)) = true := by decide +kernel

private theorem part4 :
    (((totals.drop 56).take 14).all (excluded data)) = true := by decide +kernel

private theorem part5 :
    (((totals.drop 70).take 14).all (excluded data)) = true := by decide +kernel

private theorem part6 :
    (((totals.drop 84).take 14).all (excluded data)) = true := by decide +kernel

private theorem part7 :
    ((totals.drop 98).all (excluded data)) = true := by decide +kernel

theorem caseThree : test profiles[2] = true := by
  have h := combine (f := excluded data) (i := 0) (n := 14) part0
    (combine (f := excluded data) (i := 14) (n := 14) part1
    (combine (f := excluded data) (i := 28) (n := 14) part2
    (combine (f := excluded data) (i := 42) (n := 14) part3
    (combine (f := excluded data) (i := 56) (n := 14) part4
    (combine (f := excluded data) (i := 70) (n := 14) part5
    (combine (f := excluded data) (i := 84) (n := 14) part6
    (part7)))))))
  rw [List.drop_zero] at h
  exact done (p := profiles[2]) tables h

end ConductorDescent.Interval.Echo
