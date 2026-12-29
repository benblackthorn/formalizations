module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector12 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,0,-12,-4,12,-20,20,-12,4,12,0],
     ![0,-12,16,-8,0,-8,8,0,8,-16,12],
     ![0,4,-8,-8,-12,8,-8,12,8,8,-4],
     ![0,-12,8,4,8,8,-8,-8,-4,-8,12],
     ![0,0,-8,12,8,16,-16,-8,-12,8,0],
     ![0,4,-4,8,-16,0,0,16,-8,4,-4],
     ![0,16,8,-4,0,-4,4,0,4,-8,-16]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 12: signed shape 17, five-set 27. -/
theorem accept12 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 12) (B 12)).det = 0 := by
  have row : A 12 = ![0,1,2,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 12 = ![1,4,8,9,2,3,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector12
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector12 1) = 43 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
