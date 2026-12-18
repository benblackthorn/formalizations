module

public import ConductorDescent.Interval.SevenSites.Chart
import ConductorDescent.Interval.SevenSites.Number
import Mathlib.Tactic.FinCases

/-!
# Checking the labels on all seven-digit words

An unbalanced row is irrelevant. Each of the ten blocks first checks
this necessary condition by seven powers of eight.
-/

public section

namespace ConductorDescent.Interval.SevenSites

private noncomputable def test (n : ℕ) : Bool := !fits n || decide (Valid chart (read n))

private def batch (i : ℕ) : Prop := (List.range' (i*7813) 7813).all test = true

private noncomputable instance (i : ℕ) : Decidable (batch i) := by unfold batch; infer_instance

private theorem group0 : batch 0 := by decide +kernel
private theorem group1 : batch 1 := by decide +kernel
private theorem group2 : batch 2 := by decide +kernel
private theorem group3 : batch 3 := by decide +kernel
private theorem group4 : batch 4 := by decide +kernel
private theorem group5 : batch 5 := by decide +kernel
private theorem group6 : batch 6 := by decide +kernel
private theorem group7 : batch 7 := by decide +kernel
private theorem group8 : batch 8 := by decide +kernel
private theorem group9 : batch 9 := by decide +kernel

private theorem checked (i : Fin 10) : batch i := by
  fin_cases i
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7
  · exact group8
  · exact group9

theorem valid (u : Word) : Valid chart u := by
  obtain ⟨n,h,rfl⟩ := indexed u
  have mem : n ∈ List.range' (n / 7813 * 7813) 7813 := by
    rw [List.mem_range'_1]
    omega
  have hh := List.all_eq_true.mp (checked ⟨n / 7813, by omega⟩) n mem
  intro h
  simp only [test, fits_of_stock h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hh
  exact hh h

end ConductorDescent.Interval.SevenSites
