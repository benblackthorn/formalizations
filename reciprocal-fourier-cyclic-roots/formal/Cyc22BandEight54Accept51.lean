module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel255 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![11,9,29,16,-8,-10,-34,-3,-5,-7,2],
     ![0,-10,2,14,4,16,-16,-4,-14,-2,10],
     ![0,10,-2,-14,-4,-16,16,4,14,2,-10],
     ![11,2,-7,-5,-3,-34,-10,-8,16,29,9],
     ![-11,-19,-27,-2,12,26,18,-1,-9,5,8],
     ![-22,-16,-10,40,2,8,-8,-2,26,-12,-6],
     ![-22,-6,-12,26,-2,-8,8,2,40,-10,-16],
     ![-11,8,5,-9,-1,18,26,12,-2,-27,-19]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 255: ordered column 67, short triple 1, long set 269. -/
theorem accept255 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 255) (B 255)).det = 0 := by
  have hr : A 255 = ![1,3,4,5,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 255 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel255 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel255 0) = 43 := by decide
    rw [hw]
    decide

private def kernel256 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,19,5,13,-1,-4,4,1,-13,-5,-19],
     ![0,-4,-19,-1,6,2,-2,-6,1,19,4],
     ![0,4,19,1,-6,-2,2,6,-1,-19,-4],
     ![0,-19,-5,-13,1,4,-4,-1,13,5,19],
     ![0,-25,-6,2,10,18,-18,-10,-2,6,25],
     ![0,7,14,-12,6,-9,9,-6,12,-14,-7],
     ![0,20,-4,5,-30,1,-1,30,-5,4,-20],
     ![0,-2,-4,5,14,-10,10,-14,-5,4,2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 256: ordered column 68, short triple 0, long set 27. -/
theorem accept256 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 256) (B 256)).det = 0 := by
  have hr : A 256 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 256 = ![1,2,9,10,1,5,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel256 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel256 0) = 22 := by decide
    rw [hw]
    decide

private def kernel257 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-2,7,-6,3,12,-12,-3,6,-7,2],
     ![0,12,2,-19,4,16,-16,-4,19,-2,-12],
     ![0,-12,-2,19,-4,-16,16,4,-19,2,12],
     ![0,2,-7,6,-3,-12,12,3,-6,7,-2],
     ![0,23,2,-8,-7,-6,6,7,8,-2,-23],
     ![0,-10,2,3,4,5,-5,-4,-3,-2,10],
     ![0,-9,-7,-5,8,10,-10,-8,5,7,9],
     ![0,-4,3,10,-5,-9,9,5,-10,-3,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 257: ordered column 69, short triple 0, long set 27. -/
theorem accept257 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 257) (B 257)).det = 0 := by
  have hr : A 257 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 257 = ![1,2,9,10,1,6,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel257 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel257 0) = 37 := by decide
    rw [hw]
    decide

private def kernel258 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,18,14,10,6,-20,-24,-6,-10,8,4],
     ![11,2,-18,-5,-3,-12,1,-8,5,18,9],
     ![11,9,18,5,-8,1,-12,-3,-5,-18,2],
     ![0,4,8,-10,-6,-24,-20,6,10,14,18],
     ![11,10,-2,-3,-15,-16,5,4,3,2,1],
     ![0,-14,-6,2,-12,-4,4,12,20,6,-8],
     ![0,-8,6,20,12,4,-4,-12,2,-6,-14],
     ![11,1,2,3,4,5,-16,-15,-3,-2,10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 258: ordered column 70, short triple 1, long set 399. -/
theorem accept258 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 258) (B 258)).det = 0 := by
  have hr : A 258 = ![2,5,7,9,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 258 = ![1,2,9,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel258 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel258 0) = 44 := by decide
    rw [hw]
    decide

private def kernel259 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,30,-6,-20,10,18,-18,-10,20,6,-30],
     ![-11,-15,25,10,-27,-9,20,5,-21,8,15],
     ![-11,15,8,-21,5,20,-9,-27,10,25,-15],
     ![0,-30,6,20,-10,-18,18,10,-20,-6,30],
     ![11,-1,-13,8,7,-5,-6,15,3,-20,1],
     ![0,6,-10,-4,2,8,-8,-2,4,10,-6],
     ![0,-6,10,4,-2,-8,8,2,-4,-10,6],
     ![11,1,-20,3,15,-6,-5,7,8,-13,-1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 259: ordered column 71, short triple 1, long set 149. -/
theorem accept259 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 259) (B 259)).det = 0 := by
  have hr : A 259 = ![0,3,4,7,8,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 259 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel259 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel259 0) = 4 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
