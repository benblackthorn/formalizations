module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector01 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,-4,-8,32,-16,24,-24,16,-32,8,4],
     ![0,-12,-4,0,-24,-12,12,24,0,4,12],
     ![0,-8,12,0,28,-8,8,-28,0,-12,8],
     ![0,20,-8,0,-4,20,-20,4,0,8,-20],
     ![0,20,0,-12,-12,4,-4,12,12,0,-20],
     ![0,-12,-8,-16,24,-4,4,-24,16,8,12],
     ![0,-4,16,-4,4,-24,24,-4,4,-16,4]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 1: signed shape 1, five-set 27. -/
theorem accept01 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 1) (B 1)).det = 0 := by
  have row : A 1 = ![0,1,2,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 1 = ![0,1,2,8,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector01
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector01 1) = 21 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
