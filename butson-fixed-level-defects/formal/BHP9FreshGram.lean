module

public import BHP9FreshCodec
public import BHC5BalanceTensor

public section

namespace BHP9.Fresh
open Butson.SheetMeasure.Physical (Balanced)
open scoped ComplexConjugate

theorem six : Fintype.card Site = 6 := Fintype.card_fin 6

/-- Seed coefficient in the given order for rows and in the transposed order for columns. -/
private def atSide : Bool → Site → Site → Co
  | false, i, j => Co.atom (digit i j)
  | true, i, j => Co.atom (digit j i)

/-- Entry of the selected row or column Gram matrix in exact cyclotomic coordinates. -/
private def raw (col : Bool) (i k : Site) : Co :=
  Co.addSix fun j => Co.mul (atSide col i j) (Co.adj (atSide col k j))

/-- Expected Gram entry, six on the diagonal and zero elsewhere. -/
private def target (i k : Site) : Co := Co.int (if i = k then 6 else 0)

private theorem row0 (j : Site) : raw false 0 j = target 0 j := by
  fin_cases j <;> decide

private theorem row1 (j : Site) : raw false 1 j = target 1 j := by
  fin_cases j <;> decide

private theorem row2 (j : Site) : raw false 2 j = target 2 j := by
  fin_cases j <;> decide

private theorem row3 (j : Site) : raw false 3 j = target 3 j := by
  fin_cases j <;> decide

private theorem row4 (j : Site) : raw false 4 j = target 4 j := by
  fin_cases j <;> decide

private theorem row5 (j : Site) : raw false 5 j = target 5 j := by
  fin_cases j <;> decide

private theorem col0 (j : Site) : raw true 0 j = target 0 j := by
  fin_cases j <;> decide

private theorem col1 (j : Site) : raw true 1 j = target 1 j := by
  fin_cases j <;> decide

private theorem col2 (j : Site) : raw true 2 j = target 2 j := by
  fin_cases j <;> decide

private theorem col3 (j : Site) : raw true 3 j = target 3 j := by
  fin_cases j <;> decide

private theorem col4 (j : Site) : raw true 4 j = target 4 j := by
  fin_cases j <;> decide

private theorem col5 (j : Site) : raw true 5 j = target 5 j := by
  fin_cases j <;> decide

private theorem row_ok (i j : Site) : raw false i j = target i j := by
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j

private theorem col_ok (i j : Site) : raw true i j = target i j := by
  fin_cases i
  · exact col0 j
  · exact col1 j
  · exact col2 j
  · exact col3 j
  · exact col4 j
  · exact col5 j

private theorem target_eval (i k : Site) :
    Co.ev (target i k) = if i = k then (Fintype.card Site : ℂ) else 0 := by
  by_cases h : i = k <;> simp [target, Co.ev_int, h]

theorem balanced : Balanced H := by
  refine ⟨flat, ?_, ?_⟩
  · intro i k
    have h := congrArg Co.ev (row_ok i k)
    simpa only [raw, Co.ev_addSix, Co.ev_mul, Co.ev_adj, atSide,
      Co.ev_atom, target_eval, H, Matrix.of_apply] using h
  · intro i k
    have h := congrArg Co.ev (col_ok i k)
    simpa only [raw, Co.ev_addSix, Co.ev_mul, Co.ev_adj, atSide,
      Co.ev_atom, target_eval, H, Matrix.of_apply] using h

end BHP9.Fresh
