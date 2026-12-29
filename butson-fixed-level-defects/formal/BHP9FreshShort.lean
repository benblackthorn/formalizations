module

public import BHP9FreshPowers
public import BHP9ShortProduct

public section

namespace BHP9.Fresh.Scan
open Orbit
open BHP9.Packing

/-- Fourth-power factor `D⁴-6⁴I` of the short annihilating polynomial. -/
def front : Raw := minus four (diag 1296)
/-- Quadratic factor `D²+8D+36I` for the original generator. -/
def back : Raw := plus (plus sq (scale 8 (gen 1))) (diag 36)

private theorem short_cells00 (j : Site) :
    dot front back (rep 0) (0,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells01 (j : Site) :
    dot front back (rep 0) (1,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells02 (j : Site) :
    dot front back (rep 0) (2,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells03 (j : Site) :
    dot front back (rep 0) (3,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells04 (j : Site) :
    dot front back (rep 0) (4,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells05 (j : Site) :
    dot front back (rep 0) (5,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells10 (j : Site) :
    dot front back (rep 1) (0,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells11 (j : Site) :
    dot front back (rep 1) (1,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells12 (j : Site) :
    dot front back (rep 1) (2,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells13 (j : Site) :
    dot front back (rep 1) (3,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells14 (j : Site) :
    dot front back (rep 1) (4,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells15 (j : Site) :
    dot front back (rep 1) (5,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells20 (j : Site) :
    dot front back (rep 2) (0,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells21 (j : Site) :
    dot front back (rep 2) (1,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells22 (j : Site) :
    dot front back (rep 2) (2,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells23 (j : Site) :
    dot front back (rep 2) (3,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells24 (j : Site) :
    dot front back (rep 2) (4,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells25 (j : Site) :
    dot front back (rep 2) (5,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells30 (j : Site) :
    dot front back (rep 3) (0,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells31 (j : Site) :
    dot front back (rep 3) (1,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells32 (j : Site) :
    dot front back (rep 3) (2,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells33 (j : Site) :
    dot front back (rep 3) (3,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells34 (j : Site) :
    dot front back (rep 3) (4,j) = Co.int 0 := by
  fin_cases j <;> decide

private theorem short_cells35 (j : Site) :
    dot front back (rep 3) (5,j) = Co.int 0 := by
  fin_cases j <;> decide

theorem short_cells : Cells front back (fun _ _ => Co.int 0) := by
  rintro a ⟨i,j⟩
  fin_cases a <;> fin_cases i
  · exact short_cells00 j
  · exact short_cells01 j
  · exact short_cells02 j
  · exact short_cells03 j
  · exact short_cells04 j
  · exact short_cells05 j
  · exact short_cells10 j
  · exact short_cells11 j
  · exact short_cells12 j
  · exact short_cells13 j
  · exact short_cells14 j
  · exact short_cells15 j
  · exact short_cells20 j
  · exact short_cells21 j
  · exact short_cells22 j
  · exact short_cells23 j
  · exact short_cells24 j
  · exact short_cells25 j
  · exact short_cells30 j
  · exact short_cells31 j
  · exact short_cells32 j
  · exact short_cells33 j
  · exact short_cells34 j
  · exact short_cells35 j

theorem front_stable (k : K) : stable (view k front) := by
  rw [front, view_minus, view_diag]
  exact stable_sub (four_stable k) (stable_smul _ stable_one)

theorem back_stable (k : K) : stable (view k back) := by
  rw [back, view_plus, view_plus, view_scale, view_diag]
  exact stable_add (stable_add (sq_stable k) (stable_smul _ (stable_gen k 1)))
    (stable_smul _ stable_one)

theorem short_check : ShortTest.Check (D 1) (4/3) 1 := by
  have h := zero_product 0 (front_stable 0) (back_stable 0) short_cells
  rw [front, back, view_minus, view_plus, view_plus, view_scale, view_diag,
    view_diag, four_value, sq_value, oriented 0 1 1 (by decide)] at h
  unfold ShortTest.Check
  rw [show (6:ℂ)*(4/3)*1=8 by norm_num, show (36:ℂ)*1^2=36 by norm_num]
  norm_num at h
  exact h

end BHP9.Fresh.Scan
