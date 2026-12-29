module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector28 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![-8,-10,-8,2,2,18,10,4,4,-8,-6],
     ![4,12,-6,12,-4,-14,0,-10,-4,14,-4],
     ![-4,4,-14,4,10,0,14,4,-12,6,-12],
     ![8,6,8,-4,-4,-10,-18,-2,-2,8,10],
     ![0,0,-18,-6,-4,-8,8,4,6,18,0],
     ![0,-6,-14,-4,0,-4,4,0,4,14,6],
     ![0,-6,-14,-4,0,-4,4,0,4,14,6]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 28: signed shape 34, five-set 334. -/
theorem accept28 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 28) (B 28)).det = 0 := by
  have row : A 28 = ![1,6,8,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 28 = ![1,2,9,10,0,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector28
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector28 1) = 23 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
