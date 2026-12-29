module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel295 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-8,17,-13,12,-7,7,-1,-9,5,-3],
     ![0,-8,6,-2,1,-7,7,-1,2,-6,8],
     ![-11,6,-10,7,2,-3,3,9,-7,-1,5],
     ![0,-1,-2,-3,7,-16,16,-7,3,2,1],
     ![0,-1,-2,-3,7,-16,16,-7,3,2,1],
     ![11,-5,1,7,-9,-3,3,-2,-7,10,-6],
     ![0,-8,6,-2,1,-7,7,-1,2,-6,8],
     ![0,3,-5,9,1,-7,7,-12,13,-17,8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 295: ordered column 57, short triple 1, long set 256. -/
theorem accept295 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 295) (B 295)).det = 0 := by
  have hr : A 295 = ![1,2,6,7,8,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 295 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel295 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel295 0) = 46 := by decide
    rw [hw]
    decide

private def kernel296 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![11,10,-35,19,-15,6,-17,4,25,-9,1],
     ![0,21,-13,-3,7,17,-17,-7,3,13,-21],
     ![22,-2,18,-17,-8,12,-12,-25,17,4,-9],
     ![0,4,8,1,-6,31,-31,6,-1,-8,-4],
     ![0,4,8,1,-6,31,-31,6,-1,-8,-4],
     ![-22,9,-4,-17,25,12,-12,8,17,-18,2],
     ![0,21,-13,-3,7,17,-17,-7,3,13,-21],
     ![-11,-1,9,-25,-4,17,-6,15,-19,35,-10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 296: ordered column 57, short triple 1, long set 257. -/
theorem accept296 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 296) (B 296)).det = 0 := by
  have hr : A 296 = ![1,2,6,7,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 296 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel296 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel296 0) = 33 := by decide
    rw [hw]
    decide

private def kernel297 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-5,1,-4,-9,-3,3,-2,4,10,5],
     ![0,-5,1,7,2,-3,3,-2,-7,-1,5],
     ![11,1,2,3,-7,-6,-5,-4,-3,-2,10],
     ![0,-2,7,5,3,1,-1,-3,-5,-7,2],
     ![0,-2,7,5,3,1,-1,-3,-5,-7,2],
     ![-11,-10,2,3,4,5,6,7,-3,-2,-1],
     ![0,-5,1,7,2,-3,3,-2,-7,-1,5],
     ![0,-5,-10,-4,2,-3,3,9,4,-1,5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 297: ordered column 57, short triple 1, long set 259. -/
theorem accept297 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 297) (B 297)).det = 0 := by
  have hr : A 297 = ![1,2,6,8,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 297 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel297 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel297 0) = 38 := by decide
    rw [hw]
    decide

private def kernel298 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,8,-17,13,-12,7,-7,1,9,-5,3],
     ![0,8,-6,2,-1,7,-7,1,-2,6,-8],
     ![11,-6,10,-7,-2,3,-3,-9,7,1,-5],
     ![0,1,2,3,-7,16,-16,7,-3,-2,-1],
     ![0,1,2,3,-7,16,-16,7,-3,-2,-1],
     ![-11,5,-1,-7,9,3,-3,2,7,-10,6],
     ![0,8,-6,2,-1,7,-7,1,-2,6,-8],
     ![0,-3,5,-9,-1,7,-7,12,-13,17,-8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 298: ordered column 57, short triple 1, long set 262. -/
theorem accept298 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 298) (B 298)).det = 0 := by
  have hr : A 298 = ![1,2,7,8,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 298 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel298 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel298 0) = 21 := by decide
    rw [hw]
    decide

private def kernel299 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-22,9,18,-17,3,1,-1,19,-16,-7,13],
     ![11,-2,7,5,-19,1,-1,-3,17,-7,-9],
     ![-11,-15,14,10,-16,2,9,-6,1,8,4],
     ![-22,8,16,-20,10,-4,-7,23,-24,-5,25],
     ![22,-25,5,24,-23,7,4,-10,20,-16,-8],
     ![11,-4,-8,-1,6,-9,-2,16,-10,-14,15],
     ![-11,9,7,-17,3,1,-1,19,-5,-7,2],
     ![22,-13,7,16,-19,1,-1,-3,17,-18,-9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 299: ordered column 57, short triple 1, long set 295. -/
theorem accept299 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 299) (B 299)).det = 0 := by
  have hr : A 299 = ![1,3,6,8,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 299 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel299 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel299 0) = 40 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
