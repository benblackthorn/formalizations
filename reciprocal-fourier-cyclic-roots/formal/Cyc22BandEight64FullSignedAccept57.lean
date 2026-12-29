module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector57 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![11,0,0,11,-22,11,22,-11,0,-44,22],
     ![11,0,11,11,-11,-22,-22,22,22,0,-22],
     ![-22,-22,11,0,11,22,-22,11,-22,11,22],
     ![0,0,-11,11,0,11,0,0,-33,22,0],
     ![0,0,22,-33,0,0,11,0,11,-11,0],
     ![-22,22,11,-22,11,-22,22,11,0,11,-22],
     ![11,-22,0,22,22,-22,-22,-11,11,11,0],
     ![11,22,-44,0,-11,22,11,-22,11,0,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse57 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![52,37,1,23,29,3,1],
     ![9,11,49,24,46,14,63],
     ![49,40,61,39,34,28,23],
     ![40,2,66,2,40,5,47],
     ![52,14,53,1,5,2,32],
     ![10,19,8,19,8,27,46],
     ![57,11,30,26,39,55,56]]

/-- Joint address 57: signed shape 34, six-set 40. -/
theorem accept57 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 57) (B 57)).det = 0 ∧ 7 ≤ (bank ξ (A 57) (B 57)).rank := by
  have row : A 57 = ![0,1,2,5,7,8,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 57 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector57 inverse57
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector57 2) = 42 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
