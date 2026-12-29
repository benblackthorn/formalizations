module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector21 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,-16,-12,-12,4,12,-12,-4,12,12,16],
     ![0,12,8,16,20,4,-4,-20,-16,-8,-12],
     ![0,-12,-28,-8,0,-8,8,0,8,28,12],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![0,-12,-8,-16,-20,-4,4,20,16,8,12],
     ![0,16,12,12,-4,-12,12,4,-12,-12,-16],
     ![0,12,28,8,0,8,-8,0,-8,-28,-12]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 21: signed shape 33, five-set 47. -/
theorem accept21 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 21) (B 21)).det = 0 := by
  have row : A 21 = ![0,1,3,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 21 = ![6,8,9,10,0,2,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector21
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector21 1) = 61 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
