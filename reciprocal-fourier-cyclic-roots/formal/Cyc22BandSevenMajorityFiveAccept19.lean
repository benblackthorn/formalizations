module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector19 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,-16,-12,-12,4,12,-12,-4,12,12,16],
     ![0,-12,8,4,8,8,-8,-8,-4,-8,12],
     ![0,-16,-8,4,0,4,-4,0,-4,8,16],
     ![0,12,-8,-4,-8,-8,8,8,4,8,-12],
     ![0,12,8,16,20,4,-4,-20,-16,-8,-12],
     ![0,4,0,-20,-20,-8,8,20,20,0,-4],
     ![0,16,12,12,-4,-12,12,4,-12,-12,-16]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 19: signed shape 29, five-set 60. -/
theorem accept19 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 19) (B 19)).det = 0 := by
  have row : A 19 = ![0,1,4,7,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 19 = ![3,4,6,9,6,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector19
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector19 1) = 35 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
