module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector02 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,0,0,0,0,0,0,0,0,0,0],
     ![0,-8,-8,8,4,-12,12,-4,-8,8,8],
     ![0,16,8,-4,0,-4,4,0,4,-8,-16],
     ![0,8,-12,0,16,8,-8,-16,0,12,-8],
     ![0,-8,12,0,-16,-8,8,16,0,-12,8],
     ![0,-16,-8,4,0,4,-4,0,-4,8,16],
     ![0,8,8,-8,-4,12,-12,4,8,-8,-8]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 2: signed shape 1, five-set 47. -/
theorem accept02 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 2) (B 2)).det = 0 := by
  have row : A 2 = ![0,1,3,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 2 = ![0,1,2,8,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector02
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector02 1) = 54 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
