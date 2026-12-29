module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector32 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-11,-11,0,0,0,22,0,0,-11,22,-11],
     ![-22,11,11,11,22,0,0,-22,11,-22,0],
     ![-11,0,-22,0,0,22,-22,11,11,22,-11],
     ![0,0,11,-11,22,0,11,0,0,-11,-22],
     ![0,0,0,-11,-11,-11,22,-11,0,0,22],
     ![22,-11,11,0,0,-22,-11,0,0,11,0],
     ![0,0,-22,0,-11,-11,22,11,11,-22,22],
     ![22,11,11,11,-22,0,-22,11,-22,0,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse32 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![50,24,3,4,45,50,9],
     ![26,45,25,35,16,64,16],
     ![26,61,14,59,54,29,51],
     ![44,66,23,21,15,7,27],
     ![8,1,28,52,12,35,66],
     ![36,43,34,13,63,3,52],
     ![12,28,7,17,63,13,47]]

/-- Joint address 32: signed shape 26, six-set 87. -/
theorem accept32 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 32) (B 32)).det = 0 ∧ 7 ≤ (bank ξ (A 32) (B 32)).rank := by
  have row : A 32 = ![0,1,3,7,8,9,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 32 = ![3,4,6,9,0,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector32 inverse32
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector32 2) = 36 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
