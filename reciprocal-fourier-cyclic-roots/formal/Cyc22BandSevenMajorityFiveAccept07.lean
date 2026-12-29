module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector07 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,20,4,4,-16,-4,4,16,-4,-4,-20],
     ![0,-16,-16,16,8,20,-20,-8,-16,16,16],
     ![0,20,0,-12,-12,4,-4,12,12,0,-20],
     ![0,8,-12,0,16,8,-8,-16,0,12,-8],
     ![0,-8,-8,8,4,-12,12,-4,-8,8,8],
     ![0,-12,16,-8,0,-8,8,0,8,-16,12],
     ![0,-12,16,-8,0,-8,8,0,8,-16,12]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 7: signed shape 11, five-set 67. -/
theorem accept07 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 7) (B 7)).det = 0 := by
  have row : A 7 = ![0,1,5,6,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 7 = ![1,2,3,5,0,5,6] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector07
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector07 1) = 2 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
