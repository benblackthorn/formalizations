module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector06 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-44,44,0,44,-44,0,-44,44,0,0],
     ![0,-44,0,-44,0,0,44,0,44,0,0],
     ![0,0,0,88,0,0,-88,0,0,0,0],
     ![0,-44,0,0,44,-44,0,0,44,0,0],
     ![0,0,-44,0,-44,44,0,44,0,0,0],
     ![44,-44,-44,0,44,-44,0,44,44,-44,0],
     ![44,-44,-44,-44,44,-44,44,44,44,-44,0],
     ![44,0,0,44,44,-44,-44,0,0,-44,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse06 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![17,58,13,3,15,32,7],
     ![59,61,31,2,32,2,49],
     ![21,41,45,31,7,42,36],
     ![21,54,0,35,31,18,55],
     ![55,54,57,38,16,54,32],
     ![55,30,64,33,58,10,29],
     ![25,20,64,29,40,3,41]]

/-- Joint address 6: signed shape 10, six-set 305. -/
theorem accept06 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 6) (B 6)).det = 0 ∧ 7 ≤ (bank ξ (A 6) (B 6)).rank := by
  have row : A 6 = ![1,2,4,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 6 = ![1,2,3,5,0,4,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector06 inverse06
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector06 2) = 29 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
