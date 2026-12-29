module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel185 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,-2,-3,7,-16,16,-7,3,2,1],
     ![0,-4,3,10,-5,2,-2,5,-10,-3,4],
     ![0,6,-10,7,-9,8,-8,9,-7,10,-6],
     ![0,-1,9,-14,7,6,-6,-7,14,-9,1],
     ![0,8,-6,2,-1,7,-7,1,-2,6,-8],
     ![0,7,-8,-1,6,-9,9,-6,1,8,-7],
     ![0,-14,16,-9,10,-15,15,-10,9,-16,14],
     ![0,-1,-2,8,-15,17,-17,15,-8,2,1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 185: ordered column 1, short triple 0, long set 27. -/
theorem accept185 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 185) (B 185)).det = 0 := by
  have hr : A 185 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 185 = ![0,1,2,8,0,1,4,6] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel185 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel185 0) = 13 := by decide
    rw [hw]
    decide

private def kernel186 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,1,-4,-9,8,-8,9,4,-1,-6],
     ![0,2,-7,-5,19,10,-10,-19,5,7,-2],
     ![0,8,16,-9,-12,-15,15,12,9,-16,-8],
     ![0,-16,-10,18,2,-3,3,-2,-18,10,16],
     ![0,-10,2,-8,15,5,-5,-15,8,-2,10],
     ![0,-10,-9,14,-7,5,-5,7,-14,9,10],
     ![0,4,-3,12,-6,-13,13,6,-12,3,-4],
     ![0,16,10,-18,-2,3,-3,2,18,-10,-16]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 186: ordered column 2, short triple 0, long set 27. -/
theorem accept186 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 186) (B 186)).det = 0 := by
  have hr : A 186 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 186 = ![0,1,2,8,0,2,3,6] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel186 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel186 0) = 21 := by decide
    rw [hw]
    decide

private def kernel187 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,7,-8,-1,6,2,-2,-6,1,8,-7],
     ![0,17,1,-15,2,8,-8,-2,15,-1,-17],
     ![0,-9,-7,6,8,-1,1,-8,-6,7,9],
     ![0,-15,14,10,-16,-9,9,16,-10,-14,15],
     ![0,-16,1,7,2,-3,3,-2,-7,-1,16],
     ![0,2,4,-5,-3,10,-10,3,5,-4,-2],
     ![0,8,-6,-9,10,7,-7,-10,9,6,-8],
     ![0,6,1,7,-9,-14,14,9,-7,-1,-6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 187: ordered column 3, short triple 0, long set 27. -/
theorem accept187 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 187) (B 187)).det = 0 := by
  have hr : A 187 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 187 = ![0,1,2,8,0,2,4,5] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel187 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel187 0) = 52 := by decide
    rw [hw]
    decide

private def kernel188 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,-2,8,-4,6,-6,4,-8,2,1],
     ![0,-4,3,-1,-5,-9,9,5,1,-3,4],
     ![0,-5,1,-4,13,-3,3,-13,4,-1,5],
     ![0,10,-2,-3,-4,6,-6,4,3,2,-10],
     ![0,-1,-2,8,-4,6,-6,4,-8,2,1],
     ![0,10,-2,-3,-4,6,-6,4,3,2,-10],
     ![0,-5,1,-4,13,-3,3,-13,4,-1,5],
     ![0,-4,3,-1,-5,-9,9,5,1,-3,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 188: ordered column 4, short triple 0, long set 27. -/
theorem accept188 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 188) (B 188)).det = 0 := by
  have hr : A 188 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 188 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel188 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel188 0) = 25 := by decide
    rw [hw]
    decide

private def kernel189 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-22,-17,21,15,-24,-8,19,2,-15,12,17],
     ![11,-13,-15,5,3,1,10,-3,-16,-7,24],
     ![-11,25,17,-13,-10,4,-4,-1,13,5,-25],
     ![22,5,-23,-7,31,3,-25,2,18,-10,-16],
     ![22,-17,-12,15,-2,-19,8,24,-15,-21,17],
     ![-22,16,10,-18,-2,25,-3,-31,7,23,-5],
     ![11,25,-5,-13,1,4,-4,10,13,-17,-25],
     ![-11,-24,7,16,3,-10,-1,-3,-5,15,13]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 189: ordered column 4, short triple 0, long set 64. -/
theorem accept189 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 189) (B 189)).det = 0 := by
  have hr : A 189 = ![0,1,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 189 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel189 1
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel189 1) = 30 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
