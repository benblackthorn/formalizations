module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector45 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,0,22,-44,44,22,-22,22,0,-22,22],
     ![22,0,22,-22,-22,0,-22,-22,22,0,22],
     ![-22,0,22,-22,22,22,-22,22,0,-22,0],
     ![44,-22,-22,44,-22,0,22,-44,22,0,-22],
     ![-44,22,-22,0,22,-22,22,44,-44,22,0],
     ![44,-22,0,22,-44,22,0,-22,44,-22,-22],
     ![-22,0,-22,0,22,-22,22,22,-22,22,0],
     ![22,22,0,22,-22,-22,0,-22,-22,22,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse45 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![57,55,54,41,28,61,40],
     ![63,22,14,1,34,65,2],
     ![8,23,33,7,63,29,38],
     ![32,13,20,46,57,16,17],
     ![31,48,25,30,0,14,53],
     ![60,7,40,39,55,32,35],
     ![18,33,15,37,31,51,16]]

/-- Joint address 45: signed shape 31, six-set 20. -/
theorem accept45 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 45) (B 45)).det = 0 ∧ 7 ≤ (bank ξ (A 45) (B 45)).rank := by
  have row : A 45 = ![0,1,2,3,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 45 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector45 inverse45
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector45 2) = 48 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
