module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel250 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,4,-5,-3,-1,1,3,5,-4,-2],
     ![0,-1,-2,-3,7,6,-6,-7,3,2,1],
     ![0,1,2,3,-7,-6,6,7,-3,-2,-1],
     ![0,-2,-4,5,3,1,-1,-3,-5,4,2],
     ![0,-8,-5,-2,12,4,-4,-12,2,5,8],
     ![0,1,2,3,-7,5,-5,7,-3,-2,-1],
     ![0,-7,-3,1,5,-2,2,-5,-1,3,7],
     ![0,14,6,-2,-10,-7,7,10,2,-6,-14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 250: ordered column 62, short triple 0, long set 27. -/
theorem accept250 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 250) (B 250)).det = 0 := by
  have hr : A 250 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 250 = ![1,2,9,10,0,2,4,5] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel250 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel250 0) = 22 := by decide
    rw [hw]
    decide

private def kernel251 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,7,-8,10,-5,-9,9,5,-10,8,-7],
     ![0,-9,-7,17,-3,-12,12,3,-17,7,9],
     ![0,9,7,-17,3,12,-12,-3,17,-7,-9],
     ![0,-7,8,-10,5,9,-9,-5,10,-8,7],
     ![0,3,-5,-2,1,15,-15,-1,2,5,-3],
     ![0,14,-5,-2,1,-7,7,-1,2,5,-14],
     ![0,-5,1,-4,13,-14,14,-13,4,-1,5],
     ![0,-12,9,8,-15,6,-6,15,-8,-9,12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 251: ordered column 63, short triple 0, long set 27. -/
theorem accept251 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 251) (B 251)).det = 0 := by
  have hr : A 251 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 251 = ![1,2,9,10,1,2,3,5] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel251 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel251 0) = 43 := by decide
    rw [hw]
    decide

private def kernel252 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-16,12,-15,24,-14,25,-13,15,-12,-6],
     ![22,-14,-6,2,10,-4,-18,12,-2,6,-8],
     ![22,-8,6,-2,12,-18,-4,10,2,-6,-14],
     ![0,-6,-12,15,-13,25,-14,24,-15,12,-16],
     ![0,6,12,-15,2,8,3,-13,-7,10,-6],
     ![-22,20,-4,16,-8,-10,10,-14,6,-18,24],
     ![-22,24,-18,6,-14,10,-10,-8,16,-4,20],
     ![0,-6,10,-7,-13,3,8,2,-15,12,6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 252: ordered column 64, short triple 1, long set 144. -/
theorem accept252 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 252) (B 252)).det = 0 := by
  have hr : A 252 = ![0,3,4,5,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 252 = ![1,2,9,10,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel252 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel252 0) = 56 := by decide
    rw [hw]
    decide

private def kernel253 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,23,-4,13,-14,14,-13,4,-23,-6],
     ![0,-14,-6,-9,10,-4,4,-10,9,6,14],
     ![0,14,6,9,-10,4,-4,10,-9,-6,-14],
     ![0,-6,-23,4,-13,14,-14,13,-4,23,6],
     ![0,-1,-13,8,-4,6,-6,4,-8,13,1],
     ![0,16,10,4,-24,3,-3,24,-4,-10,-16],
     ![0,5,10,-18,-2,-19,19,2,18,-10,-5],
     ![0,-20,-7,6,30,10,-10,-30,-6,7,20]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 253: ordered column 66, short triple 0, long set 27. -/
theorem accept253 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 253) (B 253)).det = 0 := by
  have hr : A 253 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 253 = ![1,2,9,10,1,4,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel253 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel253 0) = 3 := by decide
    rw [hw]
    decide

private def kernel254 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![11,-13,7,-6,3,1,-1,8,-5,15,-20],
     ![0,-10,2,-8,4,-6,6,-4,8,-2,10],
     ![0,10,-2,8,-4,6,-6,4,-8,2,-10],
     ![11,-20,15,-5,8,-1,1,3,-6,7,-13],
     ![-11,25,-27,20,-21,15,-15,10,-9,5,8],
     ![0,6,-10,18,-20,30,-30,20,-18,10,-6],
     ![0,-6,10,-18,20,-30,30,-20,18,-10,6],
     ![-11,8,5,-9,10,-15,15,-21,20,-27,25]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 254: ordered column 67, short triple 1, long set 149. -/
theorem accept254 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 254) (B 254)).det = 0 := by
  have hr : A 254 = ![0,3,4,7,8,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 254 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel254 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel254 0) = 37 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
