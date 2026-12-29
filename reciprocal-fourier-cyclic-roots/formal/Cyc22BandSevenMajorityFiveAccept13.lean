module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector13 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,8,20,-4,-16,-12,12,16,4,-20,-8],
     ![0,12,4,0,-20,12,-12,20,0,-4,-12],
     ![0,-16,-16,16,8,20,-20,-8,-16,16,16],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![0,16,16,-16,-8,-20,20,8,16,-16,-16],
     ![0,-12,-4,0,20,-12,12,-20,0,4,12],
     ![0,-8,-20,4,16,12,-12,-16,-4,20,8]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 13: signed shape 18, five-set 47. -/
theorem accept13 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 13) (B 13)).det = 0 := by
  have row : A 13 = ![0,1,3,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 13 = ![1,5,6,10,2,3,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector13
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector13 1) = 16 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
