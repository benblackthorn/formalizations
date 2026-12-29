module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel160 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-4,14,10,6,2,-2,-6,-10,-14,4],
     ![0,16,10,15,20,3,-3,-20,-15,-10,-16],
     ![0,-16,-10,-15,-20,-3,3,20,15,10,16],
     ![0,4,-14,-10,-6,-2,2,6,10,14,-4],
     ![0,12,2,3,4,5,-5,-4,-3,-2,-12],
     ![0,2,26,28,8,10,-10,-8,-28,-26,-2],
     ![0,-2,-26,-28,-8,-10,10,8,28,26,2],
     ![0,-12,-2,-3,-4,-5,5,4,3,2,12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 160: ordered column 93, short triple 0, long set 156. -/
theorem accept160 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 160) (B 160)).det = 0 := by
  have hr : A 160 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 160 = ![1,3,8,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel160 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel160 0) = 4 := by decide
    rw [hw]
    decide

private def kernel161 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,-24,8,-4,-16,16,4,-8,24,-10],
     ![0,4,8,1,5,9,-9,-5,-1,-8,-4],
     ![0,-4,-8,-1,-5,-9,9,5,1,8,4],
     ![0,-10,24,-8,4,16,-16,-4,8,-24,10],
     ![0,14,-16,9,1,-7,7,-1,-9,16,-14],
     ![0,6,-10,18,2,-14,14,-2,-18,10,-6],
     ![0,-6,10,-18,-2,14,-14,2,18,-10,6],
     ![0,-14,16,-9,-1,7,-7,1,9,-16,14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 161: ordered column 93, short triple 0, long set 175. -/
theorem accept161 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 161) (B 161)).det = 0 := by
  have hr : A 161 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 161 = ![1,3,8,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel161 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel161 0) = 31 := by decide
    rw [hw]
    decide

private def kernel162 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-5,12,18,2,-14,14,-2,-18,-12,5],
     ![0,-13,7,5,-19,-10,10,19,-5,-7,13],
     ![0,13,-7,-5,19,10,-10,-19,5,7,-13],
     ![0,5,-12,-18,-2,14,-14,2,18,12,-5],
     ![0,10,-24,-3,7,-5,5,-7,3,24,-10],
     ![0,27,10,15,20,3,-3,-20,-15,-10,-27],
     ![0,-27,-10,-15,-20,-3,3,20,15,10,27],
     ![0,-10,24,3,-7,5,-5,7,-3,-24,10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 162: ordered column 94, short triple 0, long set 27. -/
theorem accept162 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 162) (B 162)).det = 0 := by
  have hr : A 162 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 162 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel162 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel162 0) = 15 := by decide
    rw [hw]
    decide

private def kernel163 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,9,7,5,14,-10,10,-14,-5,-7,-9],
     ![0,-3,5,-9,-12,7,-7,12,9,-5,3],
     ![0,3,-5,9,12,-7,7,-12,-9,5,-3],
     ![0,-9,-7,-5,-14,10,-10,14,5,7,9],
     ![0,-7,-14,12,16,9,-9,-16,-12,14,7],
     ![0,2,-7,-16,-14,-12,12,14,16,7,-2],
     ![0,-2,7,16,14,12,-12,-14,-16,-7,2],
     ![0,7,14,-12,-16,-9,9,16,12,-14,-7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 163: ordered column 94, short triple 0, long set 47. -/
theorem accept163 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 163) (B 163)).det = 0 := by
  have hr : A 163 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 163 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel163 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel163 0) = 37 := by decide
    rw [hw]
    decide

private def kernel164 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-8,-16,-13,-10,-7,7,10,13,16,8],
     ![0,-1,9,8,7,6,-6,-7,-8,-9,1],
     ![0,1,-9,-8,-7,-6,6,7,8,9,-1],
     ![0,8,16,13,10,7,-7,-10,-13,-16,-8],
     ![0,5,-1,4,-2,3,-3,2,-4,1,-5],
     ![0,-3,-6,-9,-1,-4,4,1,9,6,3],
     ![0,3,6,9,1,4,-4,-1,-9,-6,-3],
     ![0,-5,1,-4,2,-3,3,-2,4,-1,5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 164: ordered column 94, short triple 0, long set 60. -/
theorem accept164 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 164) (B 164)).det = 0 := by
  have hr : A 164 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 164 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel164 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel164 0) = 41 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
