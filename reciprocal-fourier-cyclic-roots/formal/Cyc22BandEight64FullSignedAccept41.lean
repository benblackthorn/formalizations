module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector41 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,0,0,0,0,0,44,0,-22,0,-22],
     ![22,22,0,0,0,22,-44,0,-44,0,22],
     ![0,-44,44,0,44,-22,22,22,-44,-22,0],
     ![0,0,22,-44,0,-44,22,-44,22,44,22],
     ![0,0,0,22,0,0,0,0,22,-44,0],
     ![0,22,-44,22,-44,-44,0,22,44,0,22],
     ![-44,0,-22,0,22,44,-44,44,22,0,-22],
     ![22,0,0,0,-22,44,0,-44,0,22,-22]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse41 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![25,28,59,0,65,5,38],
     ![35,61,5,46,32,21,24],
     ![37,23,24,26,52,66,29],
     ![16,2,27,54,20,9,42],
     ![35,60,13,11,13,13,52],
     ![58,44,27,35,10,23,17],
     ![63,50,46,29,9,64,66]]

/-- Joint address 41: signed shape 29, six-set 139. -/
theorem accept41 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 41) (B 41)).det = 0 ∧ 7 ≤ (bank ξ (A 41) (B 41)).rank := by
  have row : A 41 = ![0,2,3,4,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 41 = ![6,8,9,10,0,1,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector41 inverse41
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector41 2) = 42 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
