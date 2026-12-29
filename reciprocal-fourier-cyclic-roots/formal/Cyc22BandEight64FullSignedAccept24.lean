module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector24 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![44,44,-44,0,-22,0,0,-22,-44,22,22],
     ![0,-66,0,22,0,66,0,0,-22,0,0],
     ![22,0,-22,-44,44,-44,-22,0,22,44,0],
     ![-22,0,-22,0,44,-44,-22,44,0,-22,44],
     ![-44,0,0,44,-22,-22,44,-22,0,44,-22],
     ![0,44,44,0,-44,-22,-22,-22,44,-22,0],
     ![0,0,0,0,0,22,0,66,-22,-66,0],
     ![0,-22,44,-22,0,44,22,-44,22,0,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse24 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![48,19,37,29,50,3,46],
     ![22,25,43,48,41,43,2],
     ![22,52,56,56,40,9,16],
     ![60,66,22,66,63,30,45],
     ![22,65,15,46,2,6,10],
     ![29,6,50,53,34,35,3],
     ![66,35,45,37,38,8,12]]

/-- Joint address 24: signed shape 25, six-set 139. -/
theorem accept24 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 24) (B 24)).det = 0 ∧ 7 ≤ (bank ξ (A 24) (B 24)).rank := by
  have row : A 24 = ![0,2,3,4,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 24 = ![3,4,5,10,0,1,2,9] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector24 inverse24
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector24 2) = 14 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
