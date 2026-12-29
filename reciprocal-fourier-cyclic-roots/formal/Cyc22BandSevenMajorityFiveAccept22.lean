module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector22 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![-6,2,-4,6,-4,-4,14,-8,4,-8,8],
     ![-8,-4,14,-6,-6,6,0,-10,12,-8,10],
     ![8,-10,8,-12,10,0,-6,6,6,-14,4],
     ![6,-8,8,-4,8,-14,4,4,-6,4,-2],
     ![0,-10,10,2,-4,0,0,4,-2,-10,10],
     ![0,4,4,-4,-2,6,-6,2,4,-4,-4],
     ![0,4,4,-4,-2,6,-6,2,4,-4,-4]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 22: signed shape 34, five-set 220. -/
theorem accept22 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 22) (B 22)).det = 0 := by
  have row : A 22 = ![1,2,3,5,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 22 = ![1,2,9,10,0,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector22
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector22 1) = 19 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
