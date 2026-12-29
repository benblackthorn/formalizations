module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector62 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,22,-22,66,-44,-22,0,0,44,0,0],
     ![44,22,22,-44,-22,0,44,0,-22,-22,-22],
     ![0,-22,-22,-22,66,-22,22,-22,-22,22,22],
     ![0,-44,22,-22,44,-22,0,-22,22,0,22],
     ![0,22,0,22,-22,0,-22,44,-22,22,-44],
     ![0,22,22,-22,-22,22,-22,66,-22,-22,-22],
     ![44,-22,-22,-22,0,44,0,-22,-44,22,22],
     ![-44,0,0,44,0,0,-22,-44,66,-22,22]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse62 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![21,3,45,40,12,23,35],
     ![21,7,40,3,47,26,13],
     ![5,4,9,23,45,55,22],
     ![39,23,41,2,39,12,13],
     ![21,57,35,1,22,20,56],
     ![26,52,61,50,20,23,48],
     ![2,55,37,15,16,42,14]]

/-- Joint address 62: signed shape 34, six-set 211. -/
theorem accept62 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 62) (B 62)).det = 0 ∧ 7 ≤ (bank ξ (A 62) (B 62)).rank := by
  have row : A 62 = ![0,3,4,6,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 62 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector62 inverse62
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector62 2) = 27 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
