module

public import ConductorDescent.Applications.QuarterPairs

/-!
# Certifying a real-score interval

The ordered entries account for the number of distinct
admissible records in this interval. The report identifies
the remaining tests at eight columns.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- The proposed sorted words and the much shorter report. -/
abbrev Bank := List ℕ × Report

/-- The verification of order, marks, admissibility and interval endpoints. -/
@[expose]
noncomputable def audit (g : Group) (ds : Book) (lo hi n : ℕ) (z : Bank) :=
  Scalar.check (pivot g) (score g ds) lo hi n z.1 (numbers z.2)

variable {g : Group} {ds : Book} {lo hi n : ℕ}

theorem checked (z : Bank) (h : audit g ds lo hi n z = true)
    (ha : inspect g ds z.2 = true) (hn : Settled g z.2.2.2) : Region g ds lo hi n := by
  apply Scalar.covered (xs := numbers z.2)
  · exact Scalar.window z.1 h
  exact fun _ hr _ hs => by_report ha hn hr hs

theorem checked_empty (z : Bank) (h : audit g ds lo hi n z = true)
    (ha : inspect g ds z.2 = true) (hn : z.2.2.2 = []) : Region g ds lo hi n := by
  apply checked z h ha
  rw [hn]
  exact fun _ hm => (List.not_mem_nil hm).elim

end ConductorDescent.Pentagon.Quarter
