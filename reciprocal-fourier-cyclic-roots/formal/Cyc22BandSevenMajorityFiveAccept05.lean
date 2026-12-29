module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector05 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,8,8,-8,-4,12,-12,4,8,-8,-8],
     ![0,12,-8,-4,-8,-8,8,8,4,8,-12],
     ![0,0,-4,-16,4,8,-8,-4,16,4,0],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![0,-12,8,4,8,8,-8,-8,-4,-8,12],
     ![0,-8,-8,8,4,-12,12,-4,-8,8,8],
     ![0,0,4,16,-4,-8,8,4,-16,-4,0]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 5: signed shape 7, five-set 47. -/
theorem accept05 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 5) (B 5)).det = 0 := by
  have row : A 5 = ![0,1,3,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 5 = ![0,3,9,10,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector05
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector05 1) = 32 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
