module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector23 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-11,22,11,0,0,11,0,22,-22,-22,-11],
     ![0,11,0,0,-33,0,-11,0,33,0,0],
     ![-22,-11,0,11,22,-22,22,11,0,-11,0],
     ![11,0,-22,11,22,-22,0,11,0,11,-22],
     ![-22,0,11,-22,11,11,-22,0,0,22,11],
     ![11,-22,11,11,11,22,0,-22,-22,0,0],
     ![33,11,-33,0,-11,0,0,0,0,0,0],
     ![0,-11,22,-11,-22,0,11,-22,11,0,22]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse23 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![36,36,65,4,21,47,48],
     ![53,40,60,13,60,27,65],
     ![62,64,52,1,66,28,16],
     ![64,1,35,41,29,27,8],
     ![12,34,16,22,37,22,32],
     ![20,66,4,32,49,11,26],
     ![22,27,36,21,6,39,6]]

/-- Joint address 23: signed shape 25, six-set 87. -/
theorem accept23 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 23) (B 23)).det = 0 ∧ 7 ≤ (bank ξ (A 23) (B 23)).rank := by
  have row : A 23 = ![0,1,3,7,8,9,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 23 = ![3,4,5,10,0,1,2,9] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector23 inverse23
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector23 2) = 44 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
