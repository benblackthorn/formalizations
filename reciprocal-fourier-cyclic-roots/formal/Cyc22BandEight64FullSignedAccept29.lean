module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector29 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![44,0,0,-44,-44,-22,22,0,-22,22,44],
     ![-22,0,0,22,22,44,44,0,-44,-44,-22],
     ![44,0,0,-44,0,-22,0,0,0,22,0],
     ![-22,-44,44,22,0,-22,0,0,0,22,0],
     ![-44,0,0,44,44,22,-22,0,22,-22,-44],
     ![22,44,-44,-22,0,22,0,0,0,-22,0],
     ![-44,0,0,44,0,22,0,0,0,-22,0],
     ![22,0,0,-22,-22,-44,-44,0,44,44,22]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse29 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![12,17,56,4,18,5,35],
     ![44,49,66,63,7,1,27],
     ![6,45,56,33,46,60,59],
     ![38,14,59,19,47,23,19],
     ![12,42,53,66,37,19,57],
     ![32,39,14,61,58,63,7],
     ![58,62,31,22,55,30,64]]

/-- Joint address 29: signed shape 26, six-set 32. -/
theorem accept29 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 29) (B 29)).det = 0 ∧ 7 ≤ (bank ξ (A 29) (B 29)).rank := by
  have row : A 29 = ![0,1,2,4,7,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 29 = ![3,4,6,9,0,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector29 inverse29
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector29 2) = 38 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
