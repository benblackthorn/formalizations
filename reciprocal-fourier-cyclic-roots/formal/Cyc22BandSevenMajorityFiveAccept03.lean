module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector03 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,0,-20,8,20,-4,4,-20,-8,20,0],
     ![0,4,12,-16,12,-32,32,-12,16,-12,-4],
     ![0,-4,-12,16,-12,32,-32,12,-16,12,4],
     ![0,-12,-4,0,20,-12,12,-20,0,4,12],
     ![0,12,4,0,-20,12,-12,20,0,-4,-12],
     ![0,-12,16,-8,0,-8,8,0,8,-16,12],
     ![0,12,4,0,-20,12,-12,20,0,-4,-12]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 3: signed shape 3, five-set 27. -/
theorem accept03 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 3) (B 3)).det = 0 := by
  have row : A 3 = ![0,1,2,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 3 = ![0,1,3,7,0,4,8] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector03
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector03 1) = 49 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
