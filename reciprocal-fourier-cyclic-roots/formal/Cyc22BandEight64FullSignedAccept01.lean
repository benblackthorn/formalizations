module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector01 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,0,-44,0,0,0,0,44,-44,44,0],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![44,-44,0,0,-44,88,-44,0,0,0,0],
     ![0,0,-44,0,0,0,0,44,-44,44,0],
     ![-44,44,-44,-44,44,-44,44,0,0,44,0],
     ![-44,44,-44,-44,44,-44,44,0,0,44,0],
     ![0,0,0,0,-44,44,-44,44,0,44,-44],
     ![0,0,0,0,-44,44,-44,44,0,44,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse01 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![4,11,57,6,39,37,48],
     ![1,46,13,19,61,5,56],
     ![17,62,35,46,52,2,54],
     ![16,6,53,15,62,13,36],
     ![26,9,10,1,14,3,4],
     ![46,33,48,52,18,1,3],
     ![15,56,31,34,64,32,36]]

/-- Joint address 1: signed shape 1, six-set 339. -/
theorem accept01 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 1) (B 1)).det = 0 ∧ 7 ≤ (bank ξ (A 1) (B 1)).rank := by
  have row : A 1 = ![1,3,4,7,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 1 = ![0,2,3,6,1,5,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector01 inverse01
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector01 2) = 60 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
