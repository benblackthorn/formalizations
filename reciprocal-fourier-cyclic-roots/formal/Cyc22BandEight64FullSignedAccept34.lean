module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector34 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![22,22,22,-44,22,0,0,-44,0,0,0],
     ![-22,44,0,44,-22,44,0,0,-44,-22,-22],
     ![0,22,22,-44,-22,-22,44,-44,0,0,44],
     ![0,0,44,22,0,0,-22,0,-44,22,-22],
     ![0,0,-44,0,0,22,-44,22,22,22,0],
     ![22,-44,0,-22,0,0,22,44,0,0,-22],
     ![0,0,-44,44,-22,-22,-44,22,22,0,44],
     ![-22,-44,0,0,44,-22,44,0,44,-22,-22]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse34 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![25,39,48,33,33,13,31],
     ![23,23,32,48,33,60,32],
     ![38,13,43,48,55,59,4],
     ![18,19,65,36,41,61,50],
     ![27,54,21,31,13,17,62],
     ![26,63,55,19,4,51,49],
     ![45,57,4,53,22,7,40]]

/-- Joint address 34: signed shape 26, six-set 139. -/
theorem accept34 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 34) (B 34)).det = 0 ∧ 7 ≤ (bank ξ (A 34) (B 34)).rank := by
  have row : A 34 = ![0,2,3,4,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 34 = ![3,4,6,9,0,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector34 inverse34
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector34 2) = 56 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
