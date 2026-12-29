module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector07 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-44,0,-44,0,0,0,88,0,0,0],
     ![0,-44,0,0,44,44,-44,44,-44,0,0],
     ![0,44,44,0,-44,0,-44,0,-44,0,44],
     ![-44,-44,0,-44,0,44,44,0,0,44,0],
     ![0,-44,44,-44,44,0,-44,0,0,44,0],
     ![-44,0,0,-44,-44,0,0,0,44,44,44],
     ![-44,0,0,-44,0,0,0,-44,44,44,44],
     ![0,0,44,-88,0,0,44,0,0,0,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse07 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![28,33,34,39,54,8,46],
     ![44,22,45,26,58,53,8],
     ![23,6,61,1,8,62,37],
     ![22,3,8,20,65,28,22],
     ![56,3,65,23,50,64,66],
     ![63,24,61,47,62,23,33],
     ![8,16,62,16,65,34,66]]

/-- Joint address 7: signed shape 10, six-set 374. -/
theorem accept07 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 7) (B 7)).det = 0 ∧ 7 ≤ (bank ξ (A 7) (B 7)).rank := by
  have row : A 7 = ![1,5,6,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 7 = ![1,2,3,5,0,4,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector07 inverse07
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector07 2) = 53 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
