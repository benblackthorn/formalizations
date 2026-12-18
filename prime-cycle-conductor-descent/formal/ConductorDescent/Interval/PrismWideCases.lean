module

public import ConductorDescent.Interval.PrismBatch

/-!
# Four cases with two populations of two

The first list has 615 words for each population triple.
Splitting the list keeps the separate computations small.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

private theorem left229015 :
    (((candidates 2 (2,2,9)).drop 0).take 310).all (failed (0,1,5)) = true := by
  decide +kernel

private theorem right229015 :
    ((candidates 2 (2,2,9)).drop 310).all (failed (0,1,5)) = true := by
  decide +kernel

theorem case229015 : reject (2,2,9) (0,1,5) = true := by
  have h := combine (i := 0) (n := 310) left229015 right229015
  rw [List.drop_zero] at h
  exact done h

private theorem left229051 :
    (((candidates 2 (2,2,9)).drop 0).take 310).all (failed (0,5,1)) = true := by
  decide +kernel

private theorem right229051 :
    ((candidates 2 (2,2,9)).drop 310).all (failed (0,5,1)) = true := by
  decide +kernel

theorem case229051 : reject (2,2,9) (0,5,1) = true := by
  have h := combine (i := 0) (n := 310) left229051 right229051
  rw [List.drop_zero] at h
  exact done h

private theorem left292015 :
    (((candidates 2 (2,9,2)).drop 0).take 310).all (failed (0,1,5)) = true := by
  decide +kernel

private theorem right292015 :
    ((candidates 2 (2,9,2)).drop 310).all (failed (0,1,5)) = true := by
  decide +kernel

theorem case292015 : reject (2,9,2) (0,1,5) = true := by
  have h := combine (i := 0) (n := 310) left292015 right292015
  rw [List.drop_zero] at h
  exact done h

private theorem left292051 :
    (((candidates 2 (2,9,2)).drop 0).take 310).all (failed (0,5,1)) = true := by
  decide +kernel

private theorem right292051 :
    ((candidates 2 (2,9,2)).drop 310).all (failed (0,5,1)) = true := by
  decide +kernel

theorem case292051 : reject (2,9,2) (0,5,1) = true := by
  have h := combine (i := 0) (n := 310) left292051 right292051
  rw [List.drop_zero] at h
  exact done h

end ConductorDescent.Interval.Prism
