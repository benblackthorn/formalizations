module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector00 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,-44,0,44,0,44,44,0,-44,0,0],
     ![44,44,0,-44,0,-44,-44,0,44,0,0],
     ![0,0,-44,44,0,44,0,0,0,0,-44],
     ![44,0,-44,0,44,0,0,-44,44,0,-44],
     ![-44,-44,44,44,-44,0,88,0,-44,0,0],
     ![0,0,0,44,-44,0,44,0,0,0,-44],
     ![0,44,-44,0,44,44,-44,44,44,-44,-88],
     ![44,44,-44,0,0,0,-44,0,44,0,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse00 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![53,32,51,35,5,65,28],
     ![35,4,65,63,35,3,63],
     ![62,5,31,62,59,22,27],
     ![11,56,13,49,3,33,36],
     ![7,27,11,65,42,22,27],
     ![65,5,56,50,1,60,31],
     ![46,30,30,57,4,18,16]]

/-- Joint address 0: signed shape 0, six-set 312. -/
theorem accept00 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 0) (B 0)).det = 0 ∧ 7 ≤ (bank ξ (A 0) (B 0)).rank := by
  have row : A 0 = ![1,2,5,6,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 0 = ![0,1,3,7,1,5,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector00 inverse00
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector00 2) = 10 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
