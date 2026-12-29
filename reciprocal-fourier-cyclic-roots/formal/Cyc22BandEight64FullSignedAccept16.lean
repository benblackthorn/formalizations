module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector16 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,44,44,0,-44,0,-44,0,0,44,0],
     ![0,44,0,-44,0,0,-44,0,0,0,44],
     ![0,44,44,-44,-44,0,-44,0,-44,44,44],
     ![44,0,0,44,-44,-44,-44,44,0,0,0],
     ![-44,44,44,0,0,0,-44,44,-44,0,0],
     ![-44,0,0,0,44,44,-44,44,-44,0,0],
     ![-44,0,44,-44,-44,-44,0,44,0,44,44],
     ![-44,0,44,44,0,0,0,0,-44,0,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse16 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![31,26,8,43,20,39,25],
     ![33,39,12,31,19,45,60],
     ![49,1,57,30,54,39,31],
     ![45,16,3,46,17,42,50],
     ![13,29,46,44,63,63,21],
     ![49,40,29,23,46,39,52],
     ![45,20,44,59,58,34,46]]

/-- Joint address 16: signed shape 19, six-set 290. -/
theorem accept16 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 16) (B 16)).det = 0 ∧ 7 ≤ (bank ξ (A 16) (B 16)).rank := by
  have row : A 16 = ![1,2,4,5,6,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 16 = ![2,3,7,10,4,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector16 inverse16
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector16 2) = 54 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
