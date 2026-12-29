module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector47 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-44,44,22,0,44,0,-22,22,-66,0],
     ![22,-22,0,-66,-44,-22,-22,22,44,22,66],
     ![0,-22,66,44,22,44,-22,-22,-22,-66,-22],
     ![-22,44,0,0,44,-22,0,0,-44,0,0],
     ![0,0,-66,22,-22,0,44,0,22,44,-44],
     ![-22,0,0,-44,0,0,-22,44,0,0,44],
     ![0,-22,-66,-22,-22,-22,44,22,44,66,-22],
     ![22,66,22,44,22,-22,-22,-44,-66,0,-22]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse47 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![34,5,62,24,43,53,48],
     ![62,14,26,9,23,53,14],
     ![20,52,23,45,61,39,28],
     ![21,59,18,0,3,18,15],
     ![34,5,56,6,33,50,17],
     ![38,32,36,14,14,36,31],
     ![60,34,47,36,24,19,48]]

/-- Joint address 47: signed shape 31, six-set 45. -/
theorem accept47 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 47) (B 47)).det = 0 ∧ 7 ≤ (bank ξ (A 47) (B 47)).rank := by
  have row : A 47 = ![0,1,2,5,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 47 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector47 inverse47
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector47 2) = 31 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
