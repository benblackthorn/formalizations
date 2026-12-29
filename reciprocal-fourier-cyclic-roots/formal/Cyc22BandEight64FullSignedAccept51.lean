module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector51 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,0,44,44,-44,0,0,44,-44,0,0],
     ![44,0,-44,-44,44,0,-44,44,0,0,0],
     ![-44,-44,88,0,-44,-44,44,0,-44,44,44],
     ![-44,0,44,0,-88,0,44,0,-44,44,44],
     ![-44,0,0,-44,44,0,0,-44,44,44,0],
     ![-44,44,44,-44,0,44,0,-88,0,44,0],
     ![-44,44,44,-44,0,44,-44,-44,0,88,-44],
     ![44,0,0,0,44,-44,0,44,-44,-44,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse51 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![29,23,1,48,0,38,63],
     ![22,1,35,5,4,2,65],
     ![3,55,49,7,20,42,25],
     ![1,26,10,15,49,23,10],
     ![35,45,16,60,45,17,50],
     ![13,62,63,63,0,66,1],
     ![9,66,50,24,52,56,11]]

/-- Joint address 51: signed shape 31, six-set 299. -/
theorem accept51 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 51) (B 51)).det = 0 ∧ 7 ≤ (bank ξ (A 51) (B 51)).rank := by
  have row : A 51 = ![1,2,4,6,7,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 51 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector51 inverse51
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector51 2) = 59 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
