module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector20 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,0,20,-8,24,4,-4,-24,8,-20,0],
     ![0,12,-16,8,0,8,-8,0,-8,16,-12],
     ![0,0,-12,-4,12,-20,20,-12,4,12,0],
     ![0,8,4,20,0,20,-20,0,-20,-4,-8],
     ![0,-12,-8,-16,-20,-4,4,20,16,8,12],
     ![0,4,20,16,4,-4,4,-4,-16,-20,-4],
     ![0,-12,-8,-16,-20,-4,4,20,16,8,12]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 20: signed shape 32, five-set 60. -/
theorem accept20 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 20) (B 20)).det = 0 := by
  have row : A 20 = ![0,1,4,7,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 20 = ![3,5,6,8,2,4,6] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector20
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector20 1) = 24 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
