module

public import BHP9FreshHalf

import Mathlib.Data.Matrix.Mul

public section

namespace BHP9.Fresh.Scan
open scoped Matrix

private theorem cell000 (j : Site) :
    dot (gen (lane 0)) middle (atP 0) (0,j) = half 0 0 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem cell001 (j : Site) :
    dot (gen (lane 0)) middle (atP 0) (1,j) = half 0 0 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem cell002 (j : Site) :
    dot (gen (lane 0)) middle (atP 0) (2,j) = half 0 0 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem cell003 (j : Site) :
    dot (gen (lane 0)) middle (atP 0) (3,j) = half 0 0 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem cell004 (j : Site) :
    dot (gen (lane 0)) middle (atP 0) (4,j) = half 0 0 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem cell005 (j : Site) :
    dot (gen (lane 0)) middle (atP 0) (5,j) = half 0 0 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem cell010 (j : Site) :
    dot (gen (lane 0)) middle (atP 1) (0,j) = half 0 1 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem cell011 (j : Site) :
    dot (gen (lane 0)) middle (atP 1) (1,j) = half 0 1 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem cell012 (j : Site) :
    dot (gen (lane 0)) middle (atP 1) (2,j) = half 0 1 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem cell013 (j : Site) :
    dot (gen (lane 0)) middle (atP 1) (3,j) = half 0 1 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem cell014 (j : Site) :
    dot (gen (lane 0)) middle (atP 1) (4,j) = half 0 1 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem cell015 (j : Site) :
    dot (gen (lane 0)) middle (atP 1) (5,j) = half 0 1 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem cell020 (j : Site) :
    dot (gen (lane 0)) middle (atP 2) (0,j) = half 0 2 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem cell021 (j : Site) :
    dot (gen (lane 0)) middle (atP 2) (1,j) = half 0 2 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem cell022 (j : Site) :
    dot (gen (lane 0)) middle (atP 2) (2,j) = half 0 2 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem cell023 (j : Site) :
    dot (gen (lane 0)) middle (atP 2) (3,j) = half 0 2 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem cell024 (j : Site) :
    dot (gen (lane 0)) middle (atP 2) (4,j) = half 0 2 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem cell025 (j : Site) :
    dot (gen (lane 0)) middle (atP 2) (5,j) = half 0 2 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem cell100 (j : Site) :
    dot (gen (lane 1)) middle (atP 0) (0,j) = half 1 0 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem cell101 (j : Site) :
    dot (gen (lane 1)) middle (atP 0) (1,j) = half 1 0 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem cell102 (j : Site) :
    dot (gen (lane 1)) middle (atP 0) (2,j) = half 1 0 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem cell103 (j : Site) :
    dot (gen (lane 1)) middle (atP 0) (3,j) = half 1 0 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem cell104 (j : Site) :
    dot (gen (lane 1)) middle (atP 0) (4,j) = half 1 0 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem cell105 (j : Site) :
    dot (gen (lane 1)) middle (atP 0) (5,j) = half 1 0 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem cell110 (j : Site) :
    dot (gen (lane 1)) middle (atP 1) (0,j) = half 1 1 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem cell111 (j : Site) :
    dot (gen (lane 1)) middle (atP 1) (1,j) = half 1 1 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem cell112 (j : Site) :
    dot (gen (lane 1)) middle (atP 1) (2,j) = half 1 1 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem cell113 (j : Site) :
    dot (gen (lane 1)) middle (atP 1) (3,j) = half 1 1 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem cell114 (j : Site) :
    dot (gen (lane 1)) middle (atP 1) (4,j) = half 1 1 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem cell115 (j : Site) :
    dot (gen (lane 1)) middle (atP 1) (5,j) = half 1 1 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem cell120 (j : Site) :
    dot (gen (lane 1)) middle (atP 2) (0,j) = half 1 2 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem cell121 (j : Site) :
    dot (gen (lane 1)) middle (atP 2) (1,j) = half 1 2 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem cell122 (j : Site) :
    dot (gen (lane 1)) middle (atP 2) (2,j) = half 1 2 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem cell123 (j : Site) :
    dot (gen (lane 1)) middle (atP 2) (3,j) = half 1 2 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem cell124 (j : Site) :
    dot (gen (lane 1)) middle (atP 2) (4,j) = half 1 2 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem cell125 (j : Site) :
    dot (gen (lane 1)) middle (atP 2) (5,j) = half 1 2 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem cell200 (j : Site) :
    dot (gen (lane 2)) middle (atP 0) (0,j) = half 2 0 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem cell201 (j : Site) :
    dot (gen (lane 2)) middle (atP 0) (1,j) = half 2 0 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem cell202 (j : Site) :
    dot (gen (lane 2)) middle (atP 0) (2,j) = half 2 0 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem cell203 (j : Site) :
    dot (gen (lane 2)) middle (atP 0) (3,j) = half 2 0 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem cell204 (j : Site) :
    dot (gen (lane 2)) middle (atP 0) (4,j) = half 2 0 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem cell205 (j : Site) :
    dot (gen (lane 2)) middle (atP 0) (5,j) = half 2 0 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem cell210 (j : Site) :
    dot (gen (lane 2)) middle (atP 1) (0,j) = half 2 1 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem cell211 (j : Site) :
    dot (gen (lane 2)) middle (atP 1) (1,j) = half 2 1 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem cell212 (j : Site) :
    dot (gen (lane 2)) middle (atP 1) (2,j) = half 2 1 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem cell213 (j : Site) :
    dot (gen (lane 2)) middle (atP 1) (3,j) = half 2 1 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem cell214 (j : Site) :
    dot (gen (lane 2)) middle (atP 1) (4,j) = half 2 1 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem cell215 (j : Site) :
    dot (gen (lane 2)) middle (atP 1) (5,j) = half 2 1 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem cell220 (j : Site) :
    dot (gen (lane 2)) middle (atP 2) (0,j) = half 2 2 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem cell221 (j : Site) :
    dot (gen (lane 2)) middle (atP 2) (1,j) = half 2 2 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem cell222 (j : Site) :
    dot (gen (lane 2)) middle (atP 2) (2,j) = half 2 2 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem cell223 (j : Site) :
    dot (gen (lane 2)) middle (atP 2) (3,j) = half 2 2 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem cell224 (j : Site) :
    dot (gen (lane 2)) middle (atP 2) (4,j) = half 2 2 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem cell225 (j : Site) :
    dot (gen (lane 2)) middle (atP 2) (5,j) = half 2 2 (5,j) := by
  fin_cases j <;> decide +kernel

theorem half_ok (a p : Fin 3) (q : Cell) :
    dot (gen (lane a)) middle (atP p) q = half a p q := by
  obtain ⟨i,j⟩ := q
  fin_cases a <;> fin_cases p <;> fin_cases i
  · exact cell000 j
  · exact cell001 j
  · exact cell002 j
  · exact cell003 j
  · exact cell004 j
  · exact cell005 j
  · exact cell010 j
  · exact cell011 j
  · exact cell012 j
  · exact cell013 j
  · exact cell014 j
  · exact cell015 j
  · exact cell020 j
  · exact cell021 j
  · exact cell022 j
  · exact cell023 j
  · exact cell024 j
  · exact cell025 j
  · exact cell100 j
  · exact cell101 j
  · exact cell102 j
  · exact cell103 j
  · exact cell104 j
  · exact cell105 j
  · exact cell110 j
  · exact cell111 j
  · exact cell112 j
  · exact cell113 j
  · exact cell114 j
  · exact cell115 j
  · exact cell120 j
  · exact cell121 j
  · exact cell122 j
  · exact cell123 j
  · exact cell124 j
  · exact cell125 j
  · exact cell200 j
  · exact cell201 j
  · exact cell202 j
  · exact cell203 j
  · exact cell204 j
  · exact cell205 j
  · exact cell210 j
  · exact cell211 j
  · exact cell212 j
  · exact cell213 j
  · exact cell214 j
  · exact cell215 j
  · exact cell220 j
  · exact cell221 j
  · exact cell222 j
  · exact cell223 j
  · exact cell224 j
  · exact cell225 j

/-- Complete the second conjugation at one probe by multiplying a row by the adjoint column. -/
@[expose] def tail (a : Fin 3) (i : Grid.N) : Co :=
  total fun r => Co.mul (half a (source i) r)
    (starTable (gen (lane a)) r (Grid.probe i).2)

theorem tail_value (k : K) (a : Fin 3) (i : Grid.N) :
    read k (tail a i) = push (view k (gen (lane a))) (view k middle)
      (Grid.probe i).1 (Grid.probe i).2 := by
  have row (r : Cell) : read k (half a (source i) r) =
      (view k (gen (lane a)) * view k middle) (Grid.probe i).1 r := by
    rw [← half_ok, read_dot, source_eq]
  have adj (r q : Cell) : read k (starTable (gen (lane a)) r q) =
      (view k (gen (lane a)))ᴴ r q := by
    change view k (starTable (gen (lane a))) r q = _
    rw [view_star]
  rw [push, Matrix.mul_apply]
  simp only [tail, read_total, read_mul, row, adj]

end BHP9.Fresh.Scan
