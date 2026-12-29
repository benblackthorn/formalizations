module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector09 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,4,20,16,4,-4,4,-4,-16,-20,-4],
     ![0,-20,-16,-8,-16,-16,16,16,8,16,20],
     ![0,12,-12,-20,-4,0,0,4,20,12,-12],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![0,20,16,8,16,16,-16,-16,-8,-16,-20],
     ![0,-4,-20,-16,-4,4,-4,4,16,20,4],
     ![0,-12,12,20,4,0,0,-4,-20,-12,12]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 9: signed shape 13, five-set 47. -/
theorem accept09 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 9) (B 9)).det = 0 := by
  have row : A 9 = ![0,1,3,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 9 = ![1,2,9,10,6,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector09
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector09 1) = 60 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
