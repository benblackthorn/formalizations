module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector27 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,0,44,0,0,-44,0,44,-44,44,-44],
     ![0,0,0,0,0,44,0,0,-88,44,0],
     ![-44,44,44,44,-44,0,0,0,-44,0,0],
     ![-44,44,44,44,0,0,0,-44,-44,0,0],
     ![0,44,0,-44,0,-44,0,-44,0,44,44],
     ![0,0,0,-44,44,-44,44,44,0,0,-44],
     ![0,0,0,0,88,0,0,0,-44,0,-44],
     ![-44,0,44,0,0,44,44,0,-44,0,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse27 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![8,53,27,55,47,39,17],
     ![32,15,62,32,24,61,37],
     ![44,2,44,40,42,30,8],
     ![8,26,63,31,15,9,66],
     ![41,52,28,8,51,35,11],
     ![35,35,28,20,31,38,44],
     ![63,26,18,65,18,2,54]]

/-- Joint address 27: signed shape 25, six-set 374. -/
theorem accept27 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 27) (B 27)).det = 0 ∧ 7 ≤ (bank ξ (A 27) (B 27)).rank := by
  have row : A 27 = ![1,5,6,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 27 = ![3,4,5,10,0,1,2,9] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector27 inverse27
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector27 2) = 4 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
