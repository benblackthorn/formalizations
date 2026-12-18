module

public import ConductorDescent.Interval.PrismBatch

/-!
# Six cases with populations four and nine

These first-row profiles have 140 words each. Split
the comparison into two equal intervals.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

private theorem left049033 :
    (((candidates 2 (0,4,9)).drop 0).take 70).all (failed (0,3,3)) = true := by
  decide +kernel

private theorem right049033 :
    ((candidates 2 (0,4,9)).drop 70).all (failed (0,3,3)) = true := by
  decide +kernel

theorem case049033 : reject (0,4,9) (0,3,3) = true := by
  have h := combine (i := 0) (n := 70) left049033 right049033
  rw [List.drop_zero] at h
  exact done h

private theorem left049114 :
    (((candidates 2 (0,4,9)).drop 0).take 70).all (failed (1,1,4)) = true := by
  decide +kernel

private theorem right049114 :
    ((candidates 2 (0,4,9)).drop 70).all (failed (1,1,4)) = true := by
  decide +kernel

theorem case049114 : reject (0,4,9) (1,1,4) = true := by
  have h := combine (i := 0) (n := 70) left049114 right049114
  rw [List.drop_zero] at h
  exact done h

private theorem left049141 :
    (((candidates 2 (0,4,9)).drop 0).take 70).all (failed (1,4,1)) = true := by
  decide +kernel

private theorem right049141 :
    ((candidates 2 (0,4,9)).drop 70).all (failed (1,4,1)) = true := by
  decide +kernel

theorem case049141 : reject (0,4,9) (1,4,1) = true := by
  have h := combine (i := 0) (n := 70) left049141 right049141
  rw [List.drop_zero] at h
  exact done h

private theorem left094033 :
    (((candidates 2 (0,9,4)).drop 0).take 70).all (failed (0,3,3)) = true := by
  decide +kernel

private theorem right094033 :
    ((candidates 2 (0,9,4)).drop 70).all (failed (0,3,3)) = true := by
  decide +kernel

theorem case094033 : reject (0,9,4) (0,3,3) = true := by
  have h := combine (i := 0) (n := 70) left094033 right094033
  rw [List.drop_zero] at h
  exact done h

private theorem left094114 :
    (((candidates 2 (0,9,4)).drop 0).take 70).all (failed (1,1,4)) = true := by
  decide +kernel

private theorem right094114 :
    ((candidates 2 (0,9,4)).drop 70).all (failed (1,1,4)) = true := by
  decide +kernel

theorem case094114 : reject (0,9,4) (1,1,4) = true := by
  have h := combine (i := 0) (n := 70) left094114 right094114
  rw [List.drop_zero] at h
  exact done h

private theorem left094141 :
    (((candidates 2 (0,9,4)).drop 0).take 70).all (failed (1,4,1)) = true := by
  decide +kernel

private theorem right094141 :
    ((candidates 2 (0,9,4)).drop 70).all (failed (1,4,1)) = true := by
  decide +kernel

theorem case094141 : reject (0,9,4) (1,4,1) = true := by
  have h := combine (i := 0) (n := 70) left094141 right094141
  rw [List.drop_zero] at h
  exact done h

end ConductorDescent.Interval.Prism
