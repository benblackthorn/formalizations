module

public import Cyc22BandEight64NoHoleUnequalDictionary
public import Cyc22BandEight64FullSignedCut

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

/-- Literal even and odd keys, not a set of eight residues. The indices
0 through 30 have unequal sums, 31 through 36 equal sums. -/
@[expose] def columns : Fin 37 → Fin 8 → ℕ :=
  ![![0,1,3,7,1,5,8,9],
    ![0,2,3,6,1,5,7,10],
    ![0,2,4,5,3,5,7,8],
    ![0,3,9,10,0,2,4,6],
    ![0,3,9,10,1,5,8,9],
    ![0,3,9,10,4,5,6,8],
    ![0,4,8,10,2,5,6,10],
    ![0,4,8,10,3,5,7,8],
    ![0,6,7,9,1,3,9,10],
    ![0,6,7,9,3,4,6,10],
    ![1,2,3,5,0,4,9,10],
    ![1,2,3,5,2,4,8,9],
    ![1,2,9,10,0,1,4,7],
    ![1,3,8,10,0,3,4,5],
    ![1,3,8,10,2,6,7,8],
    ![1,4,8,9,3,4,6,10],
    ![1,5,6,10,0,1,2,9],
    ![1,6,7,8,0,2,4,6],
    ![2,3,7,10,1,2,4,5],
    ![2,3,7,10,4,5,6,8],
    ![2,3,8,9,0,6,7,10],
    ![2,4,7,9,0,1,3,8],
    ![2,5,6,9,0,2,3,7],
    ![2,5,6,9,0,3,4,5],
    ![2,5,6,9,0,6,7,10],
    ![3,4,5,10,0,1,2,9],
    ![3,4,6,9,0,5,8,10],
    ![3,4,7,8,0,1,5,6],
    ![3,4,7,8,1,5,8,9],
    ![6,8,9,10,0,1,4,7],
    ![6,8,9,10,0,3,4,5],
    ![0,1,2,8,0,3,9,10],
    ![0,1,2,8,2,5,6,9],
    ![1,2,3,5,3,4,7,8],
    ![1,2,3,5,6,8,9,10],
    ![1,2,9,10,2,5,7,8],
    ![1,3,8,10,0,1,4,6]]

/-- Column entries interpreted as residues modulo eleven. -/
@[expose] def labels (k : Fin 37) (j : Fin 8) : F₁₁ := (columns k j : F₁₁)
/-- Even-side residues of the full signed column chart. -/
abbrev left (k : Fin 37) := evenSet (labels k)
/-- Odd-side residues of the full signed column chart. -/
abbrev right (k : Fin 37) := oddSet (labels k)

theorem columns_valid (k : Fin 37) :
    (left k).card = 4 ∧ (right k).card = 4 ∧
    (∑ x ∈ left k,x) = 0 ∧ (∑ x ∈ right k,x) = (if k.val < 31 then 1 else 0) ∧
    (left k ∩ right k).card ≤ 1 := by
  fin_cases k <;> decide

private def indices : Fin 37 → Fin 30 × Fin 30 :=
  ![(1,22),(3,21),(4,4),(5,12),(5,22),(5,10),(6,18),(6,4),(9,9),(9,1),(10,17),(10,15),(11,14),
      (12,0),(12,24),(14,1),(15,29),(17,12),(18,11),(18,10),(19,26),(21,8),(22,6),(22,0),(22,26),
      (24,29),(25,23),(26,19),(26,22),(29,14),(29,0),(0,5),(0,22),(10,26),(10,29),(11,23),(12,2)]

private theorem column_read (k : Fin 37) :
    left k = evenDict (indices k).1 ∧
    right k = (if k.val < 31 then oddDict (indices k).2 else evenDict (indices k).2) := by
  fin_cases k <;> decide

private theorem index_read (i : Fin 37) : ∀ j : Fin 37,
    (i.val < 31 ↔ j.val < 31) → indices i = indices j → i = j := by
  fin_cases i <;> decide

theorem shape_injective {i j : Fin 37} (p : left i = left j) (n : right i = right j) :
    i = j := by
  have same := (columns_valid i).2.2.2.1
  rw [n,(columns_valid j).2.2.2.1] at same
  have flag : i.val < 31 ↔ j.val < 31 := by
    by_cases hi : i.val < 31 <;> by_cases hj : j.val < 31 <;>
      simp [hi,hj] at same ⊢
  rw [(column_read i).1,(column_read j).1] at p
  rw [(column_read i).2,(column_read j).2] at n
  apply index_read i j flag
  apply Prod.ext (evenDict_injective p)
  by_cases h : j.val < 31
  · rw [ite_eq_left (flag.mpr h),ite_eq_left h,oddDict,oddDict] at n
    exact evenDict_injective (shifted_injective _ n)
  · rw [ite_eq_right (mt flag.mp h),ite_eq_right h] at n
    exact evenDict_injective n

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
