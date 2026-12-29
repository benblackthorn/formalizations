module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector15 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,0,-12,-4,12,24,-24,-12,4,12,0],
     ![0,12,4,0,-20,12,-12,20,0,-4,-12],
     ![0,8,8,-8,-4,12,-12,4,8,-8,-8],
     ![0,-12,16,-8,0,-8,8,0,8,-16,12],
     ![0,-8,-8,8,4,-12,12,-4,-8,8,8],
     ![0,8,0,4,4,-16,16,-4,-4,0,-8],
     ![0,-8,-8,8,4,-12,12,-4,-8,8,8]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 15: signed shape 20, five-set 27. -/
theorem accept15 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 15) (B 15)).det = 0 := by
  have row : A 15 = ![0,1,2,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 15 = ![1,6,7,8,3,4,5] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector15
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector15 1) = 16 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
