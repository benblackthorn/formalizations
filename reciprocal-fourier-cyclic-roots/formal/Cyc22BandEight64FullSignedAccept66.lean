module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector66 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,44,-44,44,0,44,44,-44,-44,-44,0],
     ![0,44,-44,44,-44,-44,44,-44,44,0,0],
     ![44,0,-44,-44,0,0,88,-44,0,0,0],
     ![0,44,0,0,0,44,0,0,-44,-44,0],
     ![0,0,-44,-44,0,0,44,0,0,0,44],
     ![44,0,0,0,-44,88,0,0,-44,-44,0],
     ![0,0,0,44,-44,44,-44,-44,44,-44,44],
     ![0,0,-44,-44,-44,44,44,0,44,-44,44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse66 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![4,31,58,50,48,20,64],
     ![28,43,61,11,54,61,20],
     ![43,30,41,3,13,52,22],
     ![18,3,49,47,34,9,12],
     ![0,47,65,27,37,4,28],
     ![50,22,49,38,45,20,60],
     ![42,30,33,51,25,10,25]]

/-- Joint address 66: signed shape 34, six-set 365. -/
theorem accept66 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 66) (B 66)).det = 0 ∧ 7 ≤ (bank ξ (A 66) (B 66)).rank := by
  have row : A 66 = ![1,4,5,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 66 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector66 inverse66
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector66 2) = 34 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
