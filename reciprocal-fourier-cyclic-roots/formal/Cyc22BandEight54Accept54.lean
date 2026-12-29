module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel270 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,4,-5,-3,10,-10,3,5,-4,-2],
     ![0,14,-5,-2,1,-7,7,-1,2,5,-14],
     ![0,-14,5,2,-1,7,-7,1,-2,-5,14],
     ![0,-2,-4,5,3,-10,10,-3,-5,4,2],
     ![0,6,1,7,-9,-14,14,9,-7,-1,-6],
     ![0,19,-17,13,-1,-26,26,1,-13,17,-19],
     ![0,-5,12,-15,2,19,-19,-2,15,-12,5],
     ![0,-20,4,-5,8,21,-21,-8,5,-4,20]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 270: ordered column 79, short triple 0, long set 27. -/
theorem accept270 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 270) (B 270)).det = 0 := by
  have hr : A 270 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 270 = ![1,3,8,10,0,1,4,6] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel270 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel270 0) = 29 := by decide
    rw [hw]
    decide

private def kernel271 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,-2,-3,7,-5,5,-7,3,2,1],
     ![0,-7,-3,1,5,9,-9,-5,-1,3,7],
     ![0,7,3,-1,-5,-9,9,5,1,-3,-7],
     ![0,1,2,3,-7,5,-5,7,-3,-2,-1],
     ![0,-13,7,-6,3,12,-12,-3,6,-7,13],
     ![0,-2,-4,5,3,1,-1,-3,-5,4,2],
     ![0,14,-16,9,1,-18,18,-1,-9,16,-14],
     ![0,1,13,-8,-7,5,-5,7,8,-13,-1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 271: ordered column 80, short triple 0, long set 27. -/
theorem accept271 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 271) (B 271)).det = 0 := by
  have hr : A 271 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 271 = ![1,3,8,10,0,2,3,6] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel271 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel271 0) = 20 := by decide
    rw [hw]
    decide

private def kernel272 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,5,2,-1,7,-7,1,-2,-5,3],
     ![0,1,-9,3,4,-6,6,-4,-3,9,-1],
     ![0,-1,9,-3,-4,6,-6,4,3,-9,1],
     ![0,3,-5,-2,1,-7,7,-1,2,5,-3],
     ![0,-1,9,-3,-4,6,-6,4,3,-9,1],
     ![0,-15,14,-12,-5,13,-13,5,12,-14,15],
     ![0,6,1,7,2,-3,3,-2,-7,-1,-6],
     ![0,10,-24,8,7,-16,16,-7,-8,24,-10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 272: ordered column 81, short triple 0, long set 27. -/
theorem accept272 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 272) (B 272)).det = 0 := by
  have hr : A 272 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 272 = ![1,3,8,10,0,2,4,5] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel272 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel272 0) = 55 := by decide
    rw [hw]
    decide

private def kernel273 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,1,-4,2,8,-8,-2,4,-1,-6],
     ![0,9,-4,-6,3,1,-1,-3,6,4,-9],
     ![0,-9,4,6,-3,-1,1,3,-6,-4,9],
     ![0,-6,-1,4,-2,-8,8,2,-4,1,6],
     ![0,10,-2,-3,7,6,-6,-7,3,2,-10],
     ![0,-1,-2,-14,-4,6,-6,4,14,2,1],
     ![0,-2,7,5,3,1,-1,-3,-5,-7,2],
     ![0,-7,-3,12,-6,-13,13,6,-12,3,7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 273: ordered column 82, short triple 0, long set 27. -/
theorem accept273 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 273) (B 273)).det = 0 := by
  have hr : A 273 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 273 = ![1,3,8,10,1,2,3,5] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel273 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel273 0) = 62 := by decide
    rw [hw]
    decide

private def kernel274 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,-12,15,-2,-8,-3,13,7,-10,6],
     ![22,-20,4,-16,8,10,-10,14,-6,18,-24],
     ![22,-24,18,-6,14,-10,10,8,-16,4,-20],
     ![0,6,-10,7,13,-3,-8,-2,15,-12,-6],
     ![0,16,-12,15,-24,14,-25,13,-15,12,6],
     ![-22,14,6,-2,-10,4,18,-12,2,-6,8],
     ![-22,8,-6,2,-12,18,4,-10,-2,6,14],
     ![0,6,12,-15,13,-25,14,-24,15,-12,16]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 274: ordered column 83, short triple 1, long set 144. -/
theorem accept274 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 274) (B 274)).det = 0 := by
  have hr : A 274 = ![0,3,4,5,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 274 = ![1,3,8,10,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel274 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel274 0) = 46 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
