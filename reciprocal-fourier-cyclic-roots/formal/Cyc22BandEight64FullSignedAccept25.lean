module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector25 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,44,-44,44,0,-44,0,0,44,0,0],
     ![0,44,-88,0,0,44,0,0,0,0,0],
     ![0,0,-44,0,0,0,-44,44,44,44,-44],
     ![0,0,-44,-44,0,0,0,44,44,44,-44],
     ![44,44,0,-44,0,-44,0,-44,0,44,0],
     ![-44,0,0,44,44,-44,44,-44,0,0,0],
     ![-44,0,-44,0,0,0,88,0,0,0,0],
     ![-44,0,-44,0,44,44,0,0,44,0,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse25 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![20,58,23,24,19,24,53],
     ![0,24,28,3,54,34,8],
     ![4,30,35,54,46,13,22],
     ![59,15,20,32,61,34,18],
     ![17,55,28,57,65,15,6],
     ![10,1,45,30,12,62,36],
     ![37,34,35,24,61,14,43]]

/-- Joint address 25: signed shape 25, six-set 290. -/
theorem accept25 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 25) (B 25)).det = 0 ∧ 7 ≤ (bank ξ (A 25) (B 25)).rank := by
  have row : A 25 = ![1,2,4,5,6,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 25 = ![3,4,5,10,0,1,2,9] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector25 inverse25
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector25 2) = 25 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
