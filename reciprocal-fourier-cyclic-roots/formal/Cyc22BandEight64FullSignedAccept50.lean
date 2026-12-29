module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector50 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![44,-22,22,0,-22,22,-22,-44,44,-22,0],
     ![-22,-22,0,-22,22,22,0,22,22,-22,0],
     ![22,0,22,0,-22,22,-22,-22,22,-22,0],
     ![-44,22,0,-22,44,-22,0,22,-44,22,22],
     ![44,0,-22,44,-44,-22,22,-22,0,22,-22],
     ![-44,22,22,-44,22,0,-22,44,-22,0,22],
     ![22,0,-22,22,-22,-22,22,-22,0,22,0],
     ![-22,0,-22,22,22,0,22,22,-22,0,-22]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse50 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![50,21,44,9,44,25,9],
     ![19,38,66,20,58,11,56],
     ![0,32,12,47,43,7,60],
     ![17,55,56,54,53,25,8],
     ![29,0,3,40,62,42,25],
     ![30,24,45,55,47,50,17],
     ![57,31,42,43,28,41,26]]

/-- Joint address 50: signed shape 31, six-set 55. -/
theorem accept50 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 50) (B 50)).det = 0 ∧ 7 ≤ (bank ξ (A 50) (B 50)).rank := by
  have row : A 50 = ![0,1,2,8,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 50 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector50 inverse50
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector50 2) = 65 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
