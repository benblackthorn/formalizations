module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector25 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,-6,-4,-8,12,-2,2,-12,8,4,6],
     ![0,-4,6,0,14,-4,4,-14,0,-6,4],
     ![0,-4,6,0,14,-4,4,-14,0,-6,4],
     ![0,-6,-4,-8,12,-2,2,-12,8,4,6],
     ![0,-2,4,4,6,-4,4,-6,-4,-4,2],
     ![0,0,-4,6,4,8,-8,-4,-6,4,0],
     ![0,0,-4,6,4,8,-8,-4,-6,4,0]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 25: signed shape 34, five-set 279. -/
theorem accept25 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 25) (B 25)).det = 0 := by
  have row : A 25 = ![1,3,4,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 25 = ![1,2,9,10,0,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector25
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector25 1) = 38 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
