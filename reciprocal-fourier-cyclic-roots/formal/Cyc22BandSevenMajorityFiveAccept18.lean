module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector18 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![2,-2,6,-6,-4,2,2,8,10,-24,6],
     ![-2,-18,14,10,-4,-2,-2,0,8,-18,14],
     ![-2,-8,-12,10,16,-14,10,2,-14,8,4],
     ![2,2,6,-4,-2,-6,10,6,-14,-2,2],
     ![4,8,-2,4,-10,8,0,-4,4,-12,0],
     ![14,-12,12,4,-8,4,2,-8,2,-6,-4],
     ![4,8,-2,4,-10,8,0,-4,4,-12,0]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 18: signed shape 22, five-set 333. -/
theorem accept18 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 18) (B 18)).det = 0 := by
  have row : A 18 = ![1,6,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 18 = ![2,3,8,9,0,4,8] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector18
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector18 1) = 46 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
