module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel285 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-2,-4,-6,14,12,-12,8,6,4,-20],
     ![-11,-3,16,2,-1,-4,15,-10,-2,-5,3],
     ![-11,3,-5,-2,-10,15,-4,-1,2,16,-3],
     ![0,-20,4,6,8,-12,12,14,-6,-4,-2],
     ![-11,-5,12,18,-9,8,3,-2,-18,-1,5],
     ![0,-10,24,-8,-18,-6,6,-4,-14,20,10],
     ![0,10,20,-14,-4,6,-6,-18,-8,24,-10],
     ![-11,5,-1,-18,-2,3,8,-9,18,12,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 285: ordered column 93, short triple 1, long set 399. -/
theorem accept285 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 285) (B 285)).det = 0 := by
  have hr : A 285 = ![2,5,7,9,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 285 = ![1,3,8,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel285 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel285 0) = 1 := by decide
    rw [hw]
    decide

private def kernel286 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,-2,-3,7,-5,16,4,3,-9,-10],
     ![11,-4,3,-1,-5,2,-2,-6,1,-3,4],
     ![0,-5,-10,-4,2,8,3,9,-7,-1,5],
     ![11,-1,-2,-3,7,6,-6,4,-8,2,-10],
     ![0,10,9,-3,-4,-16,5,-7,3,2,1],
     ![-11,10,-2,8,-4,6,-6,-7,3,2,1],
     ![0,-5,1,7,-9,-3,-8,-2,4,10,5],
     ![-11,-4,3,-1,6,2,-2,5,1,-3,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 286: ordered column 4, short triple 1, long set 128. -/
theorem accept286 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 286) (B 286)).det = 0 := by
  have hr : A 286 = ![0,2,5,8,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 286 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel286 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel286 0) = 65 := by decide
    rw [hw]
    decide

private def kernel287 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![11,3,-5,-2,1,-7,-4,10,2,-6,-3],
     ![0,1,2,3,4,-6,-5,7,8,-2,-12],
     ![0,4,-3,1,5,-2,-9,-5,10,3,-4],
     ![0,3,-5,-2,1,4,-4,-1,2,5,-3],
     ![-11,3,6,-2,-10,4,7,-1,2,5,-3],
     ![0,3,-5,-2,1,4,-4,-1,2,5,-3],
     ![0,4,-3,-10,5,9,2,-5,-1,3,-4],
     ![0,12,2,-8,-7,5,6,-4,-3,-2,-1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 287: ordered column 4, short triple 1, long set 256. -/
theorem accept287 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 287) (B 287)).det = 0 := by
  have hr : A 287 = ![1,2,6,7,8,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 287 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel287 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel287 0) = 31 := by decide
    rw [hw]
    decide

private def kernel288 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-11,10,9,-3,-15,6,16,-7,3,-9,1],
     ![-22,7,14,10,-16,-9,-2,5,12,-3,4],
     ![-11,-16,12,7,2,-3,-8,9,-7,10,5],
     ![0,-12,9,-3,7,-5,5,-7,3,-9,12],
     ![11,-1,9,-3,7,-16,-6,15,3,-9,-10],
     ![0,-12,9,-3,7,-5,5,-7,3,-9,12],
     ![11,-5,-10,7,-9,8,3,-2,-7,-12,16],
     ![22,-4,3,-12,-5,2,9,16,-10,-14,-7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 288: ordered column 4, short triple 1, long set 257. -/
theorem accept288 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 288) (B 288)).det = 0 := by
  have hr : A 288 = ![1,2,6,7,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 288 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel288 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel288 0) = 49 := by decide
    rw [hw]
    decide

private def kernel289 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-11,-5,1,7,2,8,3,-13,4,-1,5],
     ![0,2,-7,-5,-3,10,1,-8,-6,-4,20],
     ![0,-3,5,-9,-1,7,4,12,-13,-5,3],
     ![0,-5,12,-4,2,-3,3,-2,4,-12,5],
     ![11,-5,1,-4,13,-3,-8,-2,-7,-1,5],
     ![0,-5,12,-4,2,-3,3,-2,4,-12,5],
     ![0,-3,5,13,-12,-4,-7,1,9,-5,3],
     ![0,-20,4,6,8,-1,-10,3,5,7,-2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 289: ordered column 4, short triple 1, long set 259. -/
theorem accept289 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 289) (B 289)).det = 0 := by
  have hr : A 289 = ![1,2,6,8,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 289 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel289 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel289 0) = 25 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
