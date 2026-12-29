module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector14 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,-4,16,-4,4,20,-20,-4,4,-16,4],
     ![0,-8,-8,8,4,-12,12,-4,-8,8,8],
     ![0,8,-8,16,12,0,0,-12,-16,8,-8],
     ![0,12,-28,4,12,-12,12,-12,-4,28,-12],
     ![0,-8,8,-16,-12,0,0,12,16,-8,8],
     ![0,8,12,8,-8,4,-4,8,-8,-12,-8],
     ![0,-8,8,-16,-12,0,0,12,16,-8,8]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 14: signed shape 19, five-set 27. -/
theorem accept14 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 14) (B 14)).det = 0 := by
  have row : A 14 = ![0,1,2,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 14 = ![1,5,7,9,2,4,6] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector14
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector14 1) = 54 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
