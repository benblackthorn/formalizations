module

public import ConductorDescent.Interval.DigitsTests

/-!
# Four-slot rows as seven counts

There is at least one zero slot, so all six other counts
can be generated in a simplex of total at most three.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

/-- All row types, indexed by their grade multiplicities. -/
@[expose]
def rows : List (Fin 7 → ℕ) :=
  (List.range 4).flatMap fun a =>
  (List.range (4 - a)).flatMap fun b =>
  (List.range (4 - a - b)).flatMap fun c =>
  (List.range (4 - a - b - c)).flatMap fun d =>
  (List.range (4 - a - b - c - d)).flatMap fun e =>
  (List.range (4 - a - b - c - d - e)).map fun f =>
    ![4 - a - b - c - d - e - f, a, b, c, d, e, f]

theorem Four.mem {m : Fin 7 → ℕ} (h : Four m) : m ∈ rows := by
  have total : m 0 + (m 1 + (m 2 + (m 3 + (m 4 + (m 5 + m 6))))) = 4 := by
    have eq := h.1
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero] at eq
    exact eq
  have pos := h.2
  refine List.mem_flatMap.mpr ⟨m 1, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨m 2, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨m 3, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨m 4, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨m 5, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨m 6, List.mem_range.mpr (by omega), ?_⟩
  rw [show 4 - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 = m 0 by omega]
  funext i
  fin_cases i <;> rfl

end ConductorDescent.Interval.Digits
