module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector02 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,44,0,-44,0,44,-44,44,-44,44,0],
     ![0,-44,0,88,0,-44,-44,44,0,0,0],
     ![0,44,0,-88,44,0,44,0,-44,-44,44],
     ![-88,44,44,-44,44,0,-44,0,0,44,0],
     ![-44,0,44,44,44,-44,-44,0,0,0,0],
     ![-44,44,44,0,0,44,-44,-44,0,44,-44],
     ![0,0,0,44,0,0,-44,44,-44,0,0],
     ![0,-44,0,88,0,-44,-44,44,0,0,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse02 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![19,60,45,4,6,28,40],
     ![13,59,61,62,15,52,6],
     ![66,23,34,6,21,46,5],
     ![14,42,35,3,22,38,47],
     ![59,12,45,39,33,52,28],
     ![60,7,56,59,39,30,17],
     ![8,19,52,58,13,45,6]]

/-- Joint address 2: signed shape 4, six-set 305. -/
theorem accept02 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 2) (B 2)).det = 0 ∧ 7 ≤ (bank ξ (A 2) (B 2)).rank := by
  have row : A 2 = ![1,2,4,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 2 = ![0,3,9,10,1,5,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector02 inverse02
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector02 2) = 56 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
