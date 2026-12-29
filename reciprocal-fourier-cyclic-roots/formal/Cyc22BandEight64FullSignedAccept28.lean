module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector28 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-44,0,44,33,0,0,-33,-44,0,44],
     ![0,-44,-33,0,0,0,0,0,0,33,44],
     ![0,0,0,0,33,11,-11,-33,0,0,0],
     ![0,0,33,11,-44,-44,44,44,-11,-33,0],
     ![0,44,0,-44,-33,0,0,33,44,0,-44],
     ![0,0,-33,-11,44,44,-44,-44,11,33,0],
     ![0,0,0,0,-33,-11,11,33,0,0,0],
     ![0,44,33,0,0,0,0,0,0,-33,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse28 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![3,18,31,51,30,29,37],
     ![7,1,60,18,34,55,65],
     ![50,55,7,34,32,32,12],
     ![48,65,57,4,56,41,54],
     ![27,18,50,10,17,46,9],
     ![3,5,60,4,52,51,6],
     ![64,39,3,13,47,14,18]]

/-- Joint address 28: signed shape 26, six-set 31. -/
theorem accept28 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 28) (B 28)).det = 0 ∧ 7 ≤ (bank ξ (A 28) (B 28)).rank := by
  have row : A 28 = ![0,1,2,4,7,9,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 28 = ![3,4,6,9,0,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector28 inverse28
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector28 2) = 63 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
