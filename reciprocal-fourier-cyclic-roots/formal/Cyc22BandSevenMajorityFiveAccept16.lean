module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector16 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,-12,-12,12,-16,4,-4,16,-12,12,12],
     ![0,20,-8,0,-4,20,-20,4,0,8,-20],
     ![0,-16,4,8,-12,-20,20,12,-8,-4,16],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![0,16,-4,-8,12,20,-20,-12,8,4,-16],
     ![0,-20,8,0,4,-20,20,-4,0,-8,20],
     ![0,12,12,-12,16,-4,4,-16,12,-12,-12]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 16: signed shape 21, five-set 47. -/
theorem accept16 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 16) (B 16)).det = 0 := by
  have row : A 16 = ![0,1,3,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 16 = ![2,3,7,10,1,5,6] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector16
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector16 1) = 37 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
