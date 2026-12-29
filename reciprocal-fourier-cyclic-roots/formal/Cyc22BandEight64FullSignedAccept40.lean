module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector40 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-22,0,0,0,0,0,0,11,0,11],
     ![0,22,-11,0,0,0,-11,-11,-11,0,22],
     ![-11,-11,11,-22,0,-22,22,0,0,11,22],
     ![22,-11,22,0,22,-11,0,0,-11,-22,-11],
     ![0,0,0,0,-11,0,0,0,0,22,-11],
     ![-11,0,22,22,-11,22,-11,0,-11,0,-22],
     ![-22,22,-22,-11,0,11,0,22,11,0,-11],
     ![22,0,-22,11,0,0,0,-11,11,-11,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse40 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![11,34,52,34,0,39,25],
     ![11,38,1,40,2,64,28],
     ![36,59,45,10,64,10,3],
     ![17,41,59,15,33,8,22],
     ![49,18,16,57,66,1,4],
     ![13,13,59,21,22,12,49],
     ![65,65,36,24,14,0,3]]

/-- Joint address 40: signed shape 29, six-set 87. -/
theorem accept40 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 40) (B 40)).det = 0 ∧ 7 ≤ (bank ξ (A 40) (B 40)).rank := by
  have row : A 40 = ![0,1,3,7,8,9,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 40 = ![6,8,9,10,0,1,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector40 inverse40
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector40 2) = 63 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
