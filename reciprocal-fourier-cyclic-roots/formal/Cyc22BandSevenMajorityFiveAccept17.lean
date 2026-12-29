module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector17 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![-2,6,-32,14,10,-2,-2,-14,4,6,12],
     ![-6,26,-16,14,-2,-6,-6,-10,18,4,-16],
     ![6,18,4,-18,-8,8,-18,20,8,-14,-6],
     ![2,2,-6,-8,10,18,-14,-6,-10,10,2],
     ![4,-4,-6,4,10,-4,12,-24,4,-8,12],
     ![14,0,-4,12,-8,12,-6,-8,-6,10,-16],
     ![4,-4,-6,4,10,-4,12,-24,4,-8,12]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 17: signed shape 22, five-set 235. -/
theorem accept17 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 17) (B 17)).det = 0 := by
  have row : A 17 = ![1,2,4,5,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 17 = ![2,3,8,9,0,4,8] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector17
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector17 1) = 29 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
