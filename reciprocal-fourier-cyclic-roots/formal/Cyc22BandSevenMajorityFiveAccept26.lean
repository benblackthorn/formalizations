module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector26 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,-12,2,24,-8,-2,2,8,-24,-2,12],
     ![0,-4,-12,-6,-12,10,-10,12,6,12,4],
     ![0,-4,-12,-6,-12,10,-10,12,6,12,4],
     ![0,-12,2,24,-8,-2,2,8,-24,-2,12],
     ![0,12,-16,-14,0,8,-8,0,14,16,-12],
     ![0,-12,-4,0,-2,-12,12,2,0,4,12],
     ![0,-12,-4,0,-2,-12,12,2,0,4,12]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 26: signed shape 34, five-set 298. -/
theorem accept26 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 26) (B 26)).det = 0 := by
  have row : A 26 = ![1,3,7,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 26 = ![1,2,9,10,0,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector26
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector26 1) = 60 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
