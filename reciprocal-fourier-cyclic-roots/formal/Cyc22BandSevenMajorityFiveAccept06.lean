module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector06 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,-8,0,-4,-4,16,-16,4,4,0,8],
     ![0,4,-4,8,-16,0,0,16,-8,4,-4],
     ![0,-12,16,-8,0,-8,8,0,8,-16,12],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![0,12,-16,8,0,8,-8,0,-8,16,-12],
     ![0,-4,4,-8,16,0,0,-16,8,-4,4],
     ![0,8,0,4,4,-16,16,-4,-4,0,-8]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 6: signed shape 8, five-set 47. -/
theorem accept06 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 6) (B 6)).det = 0 := by
  have row : A 6 = ![0,1,3,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 6 = ![0,5,7,10,1,3,8] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector06
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector06 1) = 3 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
