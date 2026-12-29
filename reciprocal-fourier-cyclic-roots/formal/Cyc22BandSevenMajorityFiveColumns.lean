module

public import Cyc22BandSevenMajorityFiveRelation
public import Cyc22BandSevenMajorityFiveRowCover

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

/-- Orbit representatives of the ordered signed layers. The final
representative has the order-two stabilizer handled at the lift. -/
@[expose] def columns : Fin 35 → Fin 7 → ℕ :=
  ![![0,1,2,8,0,3,9],![0,1,2,8,3,9,10],![0,1,2,8,5,8,10],![0,1,3,7,0,4,8],
    ![0,1,4,6,0,5,7],![0,1,4,6,1,3,8],![0,2,4,5,1,4,7],![0,3,9,10,5,8,10],
    ![0,5,7,10,1,3,8],![0,6,7,9,1,4,7],![1,2,3,5,0,2,10],![1,2,3,5,0,5,6],
    ![1,2,3,5,6,8,9],![1,2,9,10,6,7,10],![1,3,8,10,0,5,7],![1,3,8,10,1,4,6],
    ![1,4,8,9,1,5,6],![1,4,8,9,2,3,7],![1,5,6,10,2,3,7],![1,5,7,9,2,4,6],
    ![1,6,7,8,3,4,5],![2,3,7,10,1,5,6],![2,3,8,9,0,4,8],![2,4,7,9,3,4,5],
    ![2,5,6,9,0,3,9],![2,5,6,9,5,8,10],![2,5,7,8,1,2,9],![2,5,7,8,6,7,10],
    ![3,4,6,9,1,2,9],![3,4,6,9,6,7,10],![3,4,7,8,0,2,10],![3,4,7,8,6,8,9],
    ![3,5,6,8,2,4,6],![6,8,9,10,0,2,10],![1,2,9,10,0,4,7]]

/-- Positive-side keys in the seven-column chart. -/
abbrev left (k : Fin 35) := posKeys (columns k)
/-- Negative-side keys in the seven-column chart. -/
abbrev right (k : Fin 35) := negKeys (columns k)

theorem columns_valid (k : Fin 35) :
    (left k).card = 4 ∧ (right k).card = 3 ∧ (∑ t ∈ left k,t) = 0 ∧
      (left k ∩ right k).card ≤ 1 := by
  fin_cases k <;> decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
