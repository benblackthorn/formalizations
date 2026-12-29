module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector14 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-11,22,22,0,-11,-22,0,-11,0,-11,22],
     ![-11,0,0,0,0,-11,22,0,0,0,0],
     ![0,11,-22,0,22,0,-11,11,-11,0,0],
     ![0,-11,-22,22,-22,-11,0,11,22,0,11],
     ![22,0,22,-11,22,-11,-22,-11,0,0,-11],
     ![0,-22,11,-11,-11,22,11,0,0,22,-22],
     ![0,0,-11,22,0,22,0,-11,-11,-11,0],
     ![0,0,0,-22,0,11,0,11,0,0,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse14 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![4,42,20,62,46,50,25],
     ![59,39,37,53,13,1,50],
     ![44,40,63,29,34,27,48],
     ![50,3,44,18,59,45,31],
     ![35,10,41,10,38,30,10],
     ![14,55,57,47,6,36,21],
     ![63,12,6,49,5,12,16]]

/-- Joint address 14: signed shape 19, six-set 87. -/
theorem accept14 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 14) (B 14)).det = 0 ∧ 7 ≤ (bank ξ (A 14) (B 14)).rank := by
  have row : A 14 = ![0,1,3,7,8,9,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 14 = ![2,3,7,10,4,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector14 inverse14
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector14 2) = 13 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
