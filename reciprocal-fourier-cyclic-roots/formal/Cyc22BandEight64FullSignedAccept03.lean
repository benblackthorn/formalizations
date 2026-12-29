module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector03 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-11,0,-33,11,33,0,0,0,0,0,0],
     ![11,11,11,-22,11,0,0,-22,-22,0,22],
     ![11,-22,11,0,-22,11,22,0,0,-22,11],
     ![-22,-11,22,-11,0,22,0,11,-22,11,0],
     ![0,0,11,22,-11,-11,-22,-22,22,0,11],
     ![22,11,-22,0,11,-22,11,0,11,0,-22],
     ![22,11,0,-11,-22,0,-11,0,11,22,-22],
     ![-33,0,0,11,0,0,0,33,0,-11,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse03 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![50,9,50,18,1,25,36],
     ![13,36,28,5,12,65,29],
     ![11,58,55,1,48,60,46],
     ![15,65,7,54,9,60,22],
     ![35,23,50,21,26,50,38],
     ![37,17,58,50,35,5,58],
     ![41,60,20,52,3,3,39]]

/-- Joint address 3: signed shape 10, six-set 87. -/
theorem accept03 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 3) (B 3)).det = 0 ∧ 7 ≤ (bank ξ (A 3) (B 3)).rank := by
  have row : A 3 = ![0,1,3,7,8,9,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 3 = ![1,2,3,5,0,4,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector03 inverse03
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector03 2) = 24 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
