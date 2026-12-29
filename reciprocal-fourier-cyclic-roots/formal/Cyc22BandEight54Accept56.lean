module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel280 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-8,6,9,-10,4,-4,10,-9,-6,8],
     ![0,-1,-2,8,-4,-16,16,4,-8,2,1],
     ![0,1,2,-8,4,16,-16,-4,8,-2,-1],
     ![0,8,-6,-9,10,-4,4,-10,9,6,-8],
     ![0,7,-19,-1,17,2,-2,-17,1,19,-7],
     ![0,-4,14,-1,-5,2,-2,5,1,-14,4],
     ![0,3,6,-13,-10,4,-4,10,13,-6,-3],
     ![0,-6,-1,15,-2,-8,8,2,-15,1,6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 280: ordered column 88, short triple 0, long set 27. -/
theorem accept280 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 280) (B 280)).det = 0 := by
  have hr : A 280 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 280 = ![1,3,8,10,1,6,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel280 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel280 0) = 40 := by decide
    rw [hw]
    decide

private def kernel281 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![11,14,-5,-2,-10,-7,-15,-1,2,5,8],
     ![0,10,-2,-3,-4,-5,-6,-7,3,2,12],
     ![0,12,2,3,-7,-6,-5,-4,-3,-2,10],
     ![11,8,5,2,-1,-15,-7,-10,-2,-5,14],
     ![11,2,4,-5,-3,-1,-10,3,-6,7,-2],
     ![0,-16,1,-15,2,-3,14,9,4,10,-6],
     ![0,-6,10,4,9,14,-3,2,-15,1,-16],
     ![11,-2,7,-6,3,-10,-1,-3,-5,4,2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 281: ordered column 89, short triple 1, long set 390. -/
theorem accept281 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 281) (B 281)).det = 0 := by
  have hr : A 281 = ![2,4,8,9,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 281 = ![1,3,8,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel281 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel281 0) = 6 := by decide
    rw [hw]
    decide

private def kernel282 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,3,-5,-2,1,4,7,-12,2,-6,8],
     ![-11,-1,-2,8,-4,6,-6,4,-8,2,12],
     ![-11,12,2,-8,4,-6,6,-4,8,-2,-1],
     ![0,8,-6,2,-12,7,4,1,-2,-5,3],
     ![11,-12,9,-3,7,-5,-6,4,3,2,-10],
     ![0,6,1,-4,2,-3,3,-2,4,-1,-6],
     ![0,-6,-1,4,-2,3,-3,2,-4,1,6],
     ![11,-10,2,3,4,-6,-5,7,-3,9,-12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 282: ordered column 90, short triple 1, long set 124. -/
theorem accept282 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 282) (B 282)).det = 0 := by
  have hr : A 282 = ![0,2,5,7,8,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 282 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel282 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel282 0) = 50 := by decide
    rw [hw]
    decide

private def kernel283 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-11,13,-7,-16,19,-1,1,3,-17,-4,20],
     ![0,25,6,-24,-10,4,7,32,-20,-17,-3],
     ![0,-3,-17,-20,32,7,4,-10,-24,6,25],
     ![-11,20,-4,-17,3,1,-1,19,-16,-7,13],
     ![-22,-8,6,9,12,-7,-15,-1,13,5,8],
     ![0,-18,-3,1,5,20,-20,-5,-1,3,18],
     ![0,18,3,-1,-5,-20,20,5,1,-3,-18],
     ![-22,8,5,13,-1,-15,-7,12,9,6,-8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 283: ordered column 90, short triple 1, long set 224. -/
theorem accept283 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 283) (B 283)).det = 0 := by
  have hr : A 283 = ![1,2,3,6,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 283 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel283 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel283 0) = 49 := by decide
    rw [hw]
    decide

private def kernel284 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,7,14,-1,17,2,-2,-17,1,-14,-7],
     ![0,5,-12,-7,-2,3,-3,2,7,12,-5],
     ![0,-5,12,7,2,-3,3,-2,-7,-12,5],
     ![0,-7,-14,1,-17,-2,2,17,-1,14,7],
     ![0,-12,9,-14,-4,17,-17,4,14,-9,12],
     ![0,16,-12,26,9,-19,19,-9,-26,12,-16],
     ![0,-9,-18,-16,-14,-12,12,14,16,18,9],
     ![0,5,21,4,9,14,-14,-9,-4,-21,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 284: ordered column 92, short triple 0, long set 27. -/
theorem accept284 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 284) (B 284)).det = 0 := by
  have hr : A 284 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 284 = ![1,3,8,10,2,5,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel284 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel284 0) = 7 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
