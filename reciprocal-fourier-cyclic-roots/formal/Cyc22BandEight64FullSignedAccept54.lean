module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector54 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,0,-44,-44,-44,0,44,88,0,0,0],
     ![-44,44,44,44,44,0,-44,-44,-44,0,0],
     ![44,44,0,0,0,-44,0,0,-44,-44,44],
     ![44,44,44,44,0,-44,-44,0,-44,-44,0],
     ![0,0,0,0,88,44,0,-44,-44,-44,0],
     ![44,0,-44,-44,0,-44,-44,0,44,44,44],
     ![44,44,-44,-44,0,0,-44,0,0,0,44],
     ![-44,0,0,-44,-44,-44,0,44,44,44,44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse54 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![8,63,26,37,34,42,59],
     ![24,61,39,22,55,8,59],
     ![46,5,1,4,11,37,30],
     ![32,47,17,61,11,40,60],
     ![8,57,26,19,24,39,28],
     ![9,39,11,36,39,47,20],
     ![57,14,13,11,39,30,37]]

/-- Joint address 54: signed shape 31, six-set 365. -/
theorem accept54 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 54) (B 54)).det = 0 ∧ 7 ≤ (bank ξ (A 54) (B 54)).rank := by
  have row : A 54 = ![1,4,5,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 54 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector54 inverse54
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector54 2) = 53 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
