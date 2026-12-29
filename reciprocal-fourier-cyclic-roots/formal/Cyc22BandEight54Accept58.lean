module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel290 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-11,-3,5,2,-1,7,4,-10,-2,6,3],
     ![0,-1,-2,-3,-4,6,5,-7,-8,2,12],
     ![0,-4,3,-1,-5,2,9,5,-10,-3,4],
     ![0,-3,5,2,-1,-4,4,1,-2,-5,3],
     ![11,-3,-6,2,10,-4,-7,1,-2,-5,3],
     ![0,-3,5,2,-1,-4,4,1,-2,-5,3],
     ![0,-4,3,10,-5,-9,-2,5,1,-3,4],
     ![0,-12,-2,8,7,-5,-6,4,3,2,1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 290: ordered column 4, short triple 1, long set 262. -/
theorem accept290 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 290) (B 290)).det = 0 := by
  have hr : A 290 = ![1,2,7,8,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 290 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel290 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel290 0) = 36 := by decide
    rw [hw]
    decide

private def kernel291 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![11,-13,-4,-17,25,1,-1,-14,-5,4,13],
     ![11,-8,17,-13,12,-18,18,-12,13,-6,-14],
     ![11,1,13,-19,4,-17,17,-4,8,-2,-12],
     ![0,-13,-15,5,14,1,-1,-25,6,15,13],
     ![-11,-13,-4,5,14,1,-1,-25,17,4,13],
     ![0,-13,-15,-6,25,1,-1,-14,-5,15,13],
     ![-11,12,2,-8,4,-17,17,-4,19,-13,-1],
     ![-11,14,6,-13,12,-18,18,-12,13,-17,8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 291: ordered column 4, short triple 1, long set 295. -/
theorem accept291 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 291) (B 291)).det = 0 := by
  have hr : A 291 = ![1,3,6,8,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 291 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel291 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel291 0) = 16 := by decide
    rw [hw]
    decide

private def kernel292 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-33,8,27,-9,-23,18,26,-21,-13,17,3],
     ![-22,-1,20,8,-26,-5,16,-7,-8,13,12],
     ![-11,-26,14,21,-16,-9,20,5,-21,8,15],
     ![0,-14,5,13,-1,-15,15,1,-13,-5,14],
     ![33,-3,-17,13,21,-26,-18,23,9,-27,-8],
     ![0,-14,5,13,-1,-15,15,1,-13,-5,14],
     ![11,-15,-8,21,-5,-20,9,16,-21,-14,26],
     ![22,-12,-13,8,7,-16,5,26,-8,-20,1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 292: ordered column 4, short triple 1, long set 331. -/
theorem accept292 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 292) (B 292)).det = 0 := by
  have hr : A 292 = ![1,6,7,8,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 292 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel292 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel292 0) = 9 := by decide
    rw [hw]
    decide

/-- Address 293: ordered column 4, short triple 1, long set 401. -/
theorem accept293 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 293) (B 293)).det = 0 := by
  have hr : A 293 = ![2,6,7,8,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 293 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel292 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel292 0) = 9 := by decide
    rw [hw]
    decide

private def kernel294 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,9,8,7,-16,-6,-7,3,2,1],
     ![0,-1,-13,8,-4,6,-6,4,3,2,1],
     ![11,9,7,-6,-8,1,-1,8,-5,-7,-9],
     ![11,-7,-3,-10,5,-2,2,-5,-1,3,7],
     ![-11,-7,-3,1,5,-2,2,-5,10,3,7],
     ![-11,9,7,5,-8,1,-1,8,6,-7,-9],
     ![0,-1,-2,-3,-4,6,-6,4,-8,13,1],
     ![0,-1,-2,-3,7,6,16,-7,-8,-9,1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 294: ordered column 57, short triple 1, long set 128. -/
theorem accept294 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 294) (B 294)).det = 0 := by
  have hr : A 294 = ![0,2,5,8,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 294 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel294 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel294 0) = 11 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
