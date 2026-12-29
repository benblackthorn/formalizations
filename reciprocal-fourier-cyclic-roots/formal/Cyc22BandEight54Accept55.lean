module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel275 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-15,14,10,-16,2,9,-6,1,-3,4],
     ![11,-6,-1,4,-2,3,-3,2,7,-10,-5],
     ![11,-5,-10,7,2,-3,3,-2,4,-1,-6],
     ![0,4,-3,1,-6,9,2,-16,10,14,-15],
     ![0,-3,-6,2,10,-4,-7,12,-2,-5,3],
     ![11,-2,-15,5,14,-10,-1,8,-5,-7,2],
     ![11,2,-7,-5,8,-1,-10,14,5,-15,-2],
     ![0,3,-5,-2,12,-7,-4,10,2,-6,-3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 275: ordered column 84, short triple 1, long set 390. -/
theorem accept275 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 275) (B 275)).det = 0 := by
  have hr : A 275 = ![2,4,8,9,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 275 = ![1,3,8,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel275 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel275 0) = 52 := by decide
    rw [hw]
    decide

private def kernel276 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,15,6,19,-1,1,-19,-6,-15,-2],
     ![0,-8,-16,-2,1,4,-4,-1,2,16,8],
     ![0,8,16,2,-1,-4,4,1,-2,-16,-8],
     ![0,-2,-15,-6,-19,1,-1,19,6,15,2],
     ![0,4,-14,1,-6,-13,13,6,-1,14,-4],
     ![0,-9,4,6,8,10,-10,-8,-6,-4,9],
     ![0,-9,-18,-16,-3,-1,1,3,16,18,9],
     ![0,14,28,9,1,4,-4,-1,-9,-28,-14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 276: ordered column 85, short triple 0, long set 27. -/
theorem accept276 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 276) (B 276)).det = 0 := by
  have hr : A 276 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 276 = ![1,3,8,10,1,4,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel276 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel276 0) = 33 := by decide
    rw [hw]
    decide

private def kernel277 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-3,1,-6,9,2,-5,-1,-8,7],
     ![0,6,12,-4,-20,8,14,-2,4,-12,-6],
     ![0,-6,-12,4,-2,14,8,-20,-4,12,6],
     ![0,7,-8,-1,-5,2,9,-6,1,-3,4],
     ![0,6,1,-15,2,-3,14,9,-7,-12,5],
     ![0,12,2,-8,4,-6,6,-4,8,-2,-12],
     ![0,-12,-2,8,-4,6,-6,4,-8,2,12],
     ![0,5,-12,-7,9,14,-3,2,-15,1,6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 277: ordered column 86, short triple 1, long set 424. -/
theorem accept277 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 277) (B 277)).det = 0 := by
  have hr : A 277 = ![3,4,7,9,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 277 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel277 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel277 0) = 30 := by decide
    rw [hw]
    decide

private def kernel278 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-11,3,6,-2,1,4,-15,-1,13,5,-3],
     ![-22,10,20,-14,-4,6,-6,4,14,2,-10],
     ![-22,-10,2,14,4,-6,6,-4,-14,20,10],
     ![-11,-3,5,13,-1,-15,4,1,-2,6,3],
     ![-11,-1,-2,-14,7,6,5,-7,-19,13,23],
     ![0,-2,-4,-6,14,12,-12,-14,6,4,2],
     ![0,2,4,6,-14,-12,12,14,-6,-4,-2],
     ![-11,23,13,-19,-7,5,6,7,-14,-2,-1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 278: ordered column 86, short triple 1, long set 431. -/
theorem accept278 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 278) (B 278)).det = 0 := by
  have hr : A 278 = ![3,5,6,9,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 278 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel278 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel278 0) = 1 := by decide
    rw [hw]
    decide

private def kernel279 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,9,8,7,6,-6,-7,-8,-9,1],
     ![0,-7,-14,1,5,-2,2,-5,-1,14,7],
     ![0,7,14,-1,-5,2,-2,5,1,-14,-7],
     ![0,1,-9,-8,-7,-6,6,7,8,9,-1],
     ![0,12,-9,3,-7,-17,17,7,-3,9,-12],
     ![0,5,-1,4,9,3,-3,-9,-4,1,-5],
     ![0,-14,-6,-9,-1,7,-7,1,9,6,14],
     ![0,-3,16,2,-1,7,-7,1,-2,-16,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 279: ordered column 87, short triple 0, long set 27. -/
theorem accept279 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 279) (B 279)).det = 0 := by
  have hr : A 279 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 279 = ![1,3,8,10,1,5,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel279 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel279 0) = 23 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
