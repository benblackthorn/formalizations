module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector38 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,44,-44,44,-44,-44,0,0,44,44,0],
     ![-44,0,-44,44,0,0,44,0,0,44,-44],
     ![-44,44,0,44,-44,-44,0,0,44,0,0],
     ![-44,0,0,-44,-44,44,0,44,44,-44,44],
     ![-44,0,44,44,0,0,-44,-44,44,-44,44],
     ![-44,44,-44,44,44,0,44,-44,-44,0,0],
     ![-44,0,0,44,0,0,-44,-44,44,0,44],
     ![-44,-44,44,0,0,44,0,0,44,-44,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse38 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![17,58,5,20,27,36,24],
     ![6,58,5,20,65,25,62],
     ![53,37,39,22,3,27,60],
     ![19,21,61,35,6,31,43],
     ![59,48,55,36,7,20,51],
     ![22,12,20,44,17,38,10],
     ![52,2,7,10,28,37,62]]

/-- Joint address 38: signed shape 26, six-set 374. -/
theorem accept38 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 38) (B 38)).det = 0 ∧ 7 ≤ (bank ξ (A 38) (B 38)).rank := by
  have row : A 38 = ![1,5,6,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 38 = ![3,4,6,9,0,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector38 inverse38
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector38 2) = 17 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
