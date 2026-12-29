module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector36 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-44,-44,44,-44,44,-44,0,44,44,0],
     ![44,0,0,44,-44,0,-44,-44,44,0,0],
     ![0,-44,-44,44,0,44,-44,0,0,44,0],
     ![0,44,-44,-44,0,0,-44,44,-44,44,44],
     ![-44,0,0,44,44,0,-44,44,-44,44,-44],
     ![44,0,44,44,-44,44,-44,0,0,-44,-44],
     ![-44,0,0,44,0,0,-44,44,0,44,-44],
     ![0,44,0,0,44,-44,-44,0,-44,44,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse36 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![46,17,50,29,62,52,18],
     ![35,17,50,29,33,41,56],
     ![38,12,55,52,8,58,40],
     ![60,53,62,65,29,6,61],
     ![31,26,6,21,11,9,19],
     ![57,3,12,58,14,29,48],
     ![32,65,43,29,39,43,31]]

/-- Joint address 36: signed shape 26, six-set 290. -/
theorem accept36 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 36) (B 36)).det = 0 ∧ 7 ≤ (bank ξ (A 36) (B 36)).rank := by
  have row : A 36 = ![1,2,4,5,6,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 36 = ![3,4,6,9,0,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector36 inverse36
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector36 2) = 55 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
