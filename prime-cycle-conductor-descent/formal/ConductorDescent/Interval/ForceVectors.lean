module

public import ConductorDescent.Interval.ThirdTally
public import ConductorDescent.Interval.DigitsLag

/-!
# Possible grade multiplicities at a lag

Generate the multiplicities of the six nonzero grades, with sum
at most six. Retain vectors whose first moment is zero modulo seven.
-/

public section

namespace ConductorDescent.Interval.Force

universe u v

open Boundary Finset Digits Third
open scoped Classical

/-- A list of all the possible short grade vectors at a nonidentity lag. -/
@[expose]
def vectors : List (Fin 7 → ℕ) :=
  (List.range 7).flatMap fun a =>
  (List.range (7 - a)).flatMap fun b =>
  (List.range (7 - a - b)).flatMap fun c =>
  (List.range (7 - a - b - c)).flatMap fun d =>
  (List.range (7 - a - b - c - d)).flatMap fun e =>
  ((List.range (7 - a - b - c - d - e)).filter fun f =>
    decide ((a + b*2 + c*3 + d*4 + e*5 + f*6) % 7 = 0)).map fun f =>
      ![8 - a - b - c - d - e - f, a, b, c, d, e, f]

theorem member {m : Fin 7 → ℕ} (h : Eight m) : m ∈ vectors := by
  obtain ⟨eq, pos, mod⟩ := h
  rw [← total_eq, total] at eq mod
  have zero : (m 1 + m 2*2 + m 3*3 + m 4*4 + m 5*5 + m 6*6) % 7 = 0 := by
    simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one, zero_add] at mod
    change (m 1 + (m 2*2 + (m 3*3 + (m 4*4 + (m 5*5 + m 6*6))))) % 7 = 0 at mod
    simpa only [add_assoc] using mod
  refine List.mem_flatMap.mpr ⟨m 1, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨m 2, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨m 3, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨m 4, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨m 5, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨m 6, List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega), decide_eq_true zero⟩, ?_⟩
  rw [show 8 - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 = m 0 by omega]
  funext i
  fin_cases i <;> rfl

end ConductorDescent.Interval.Force
