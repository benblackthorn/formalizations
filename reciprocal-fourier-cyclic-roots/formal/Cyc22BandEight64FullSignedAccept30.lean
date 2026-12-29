module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector30 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![22,0,-44,-44,-22,22,44,44,0,-22,0],
     ![44,44,22,0,0,0,0,-22,-44,-44,0],
     ![0,0,-22,-22,-22,22,22,22,0,0,0],
     ![-22,-22,0,44,22,-22,-44,0,22,22,0],
     ![-22,0,44,44,22,-22,-44,-44,0,22,0],
     ![22,22,0,-44,-22,22,44,0,-22,-22,0],
     ![0,0,22,22,22,-22,-22,-22,0,0,0],
     ![-44,-44,-22,0,0,0,0,22,44,44,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse30 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![37,44,51,6,1,50,22],
     ![19,22,4,61,24,23,40],
     ![28,50,65,16,23,46,2],
     ![6,25,52,62,50,19,41],
     ![56,52,4,32,58,58,10],
     ![28,32,55,58,50,29,60],
     ![28,43,37,33,62,43,26]]

/-- Joint address 30: signed shape 26, six-set 35. -/
theorem accept30 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 30) (B 30)).det = 0 ∧ 7 ≤ (bank ξ (A 30) (B 30)).rank := by
  have row : A 30 = ![0,1,2,4,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 30 = ![3,4,6,9,0,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector30 inverse30
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector30 2) = 3 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
