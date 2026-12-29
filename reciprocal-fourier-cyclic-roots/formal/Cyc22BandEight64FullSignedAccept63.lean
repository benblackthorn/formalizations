module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector63 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,0,-88,0,0,-44,44,44,44,0,44],
     ![-44,88,-44,44,0,-44,0,0,-44,0,44],
     ![0,44,-44,44,44,0,-44,44,-44,0,-44],
     ![0,0,-44,-44,0,0,0,0,88,0,0],
     ![0,0,0,88,0,0,0,0,-44,-44,0],
     ![0,-44,0,-44,44,-44,0,44,44,-44,44],
     ![-44,44,0,-44,0,0,-44,0,44,-44,88],
     ![-44,44,0,44,44,44,-44,0,0,-88,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse63 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![46,7,55,36,39,40,1],
     ![56,27,59,24,48,52,45],
     ![8,50,10,37,54,13,41],
     ![39,4,13,46,28,64,55],
     ![33,0,40,65,56,32,30],
     ![5,37,48,38,36,41,58],
     ![23,22,11,50,11,39,29]]

/-- Joint address 63: signed shape 34, six-set 299. -/
theorem accept63 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 63) (B 63)).det = 0 ∧ 7 ≤ (bank ξ (A 63) (B 63)).rank := by
  have row : A 63 = ![1,2,4,6,7,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 63 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector63 inverse63
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector63 2) = 10 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
