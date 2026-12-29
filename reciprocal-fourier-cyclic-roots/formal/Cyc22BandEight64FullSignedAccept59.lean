module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector59 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![22,0,0,-22,44,22,-88,22,44,0,-44],
     ![44,0,-22,-22,0,44,-22,0,22,-44,0],
     ![-44,22,0,0,0,22,-22,-44,66,-22,22],
     ![-22,-22,44,-22,-22,22,22,0,-66,44,22],
     ![-22,22,44,-66,0,22,22,-22,-22,44,-22],
     ![-44,22,-22,66,-44,-22,22,0,0,0,22],
     ![44,0,-44,22,0,-22,44,0,-22,-22,0],
     ![22,-44,0,44,22,-88,22,44,-22,0,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse59 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![3,20,39,34,0,44,2],
     ![46,2,26,56,19,8,3],
     ![48,49,1,15,29,16,45],
     ![35,64,62,23,14,39,28],
     ![14,45,55,21,62,17,32],
     ![49,34,24,13,13,52,12],
     ![7,54,61,39,64,25,12]]

/-- Joint address 59: signed shape 34, six-set 51. -/
theorem accept59 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 59) (B 59)).det = 0 ∧ 7 ≤ (bank ξ (A 59) (B 59)).rank := by
  have row : A 59 = ![0,1,2,6,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 59 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector59 inverse59
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector59 2) = 61 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
