module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel075 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,9,-4,16,-8,12,-12,8,-16,4,-9],
     ![0,1,-9,3,-7,5,-5,7,-3,9,-1],
     ![0,-1,9,-3,7,-5,5,-7,3,-9,1],
     ![0,-9,4,-16,8,-12,12,-8,16,-4,9],
     ![0,7,-8,10,-5,2,-2,5,-10,8,-7],
     ![0,-2,-4,-6,3,-10,10,-3,6,4,2],
     ![0,2,4,6,-3,10,-10,3,-6,-4,-2],
     ![0,-7,8,-10,5,-2,2,-5,10,-8,7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 75: ordered column 75, short triple 0, long set 67. -/
theorem accept075 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 75) (B 75)).det = 0 := by
  have hr : A 75 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 75 = ![1,2,9,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel075 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel075 0) = 51 := by decide
    rw [hw]
    decide

private def kernel076 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,12,7,-20,-25,25,20,-7,-12,-6],
     ![0,-14,-50,-53,-1,18,-18,1,53,50,14],
     ![0,14,50,53,1,-18,18,-1,-53,-50,-14],
     ![0,-6,-12,-7,20,25,-25,-20,7,12,6],
     ![0,-21,-53,-30,26,27,-27,-26,30,53,21],
     ![0,-16,-21,-48,-42,-14,14,42,48,21,16],
     ![0,16,21,48,42,14,-14,-42,-48,-21,-16],
     ![0,21,53,30,-26,-27,27,26,-30,-53,-21]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 76: ordered column 75, short triple 0, long set 102. -/
theorem accept076 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 76) (B 76)).det = 0 := by
  have hr : A 76 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 76 = ![1,2,9,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel076 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel076 0) = 22 := by decide
    rw [hw]
    decide

private def kernel077 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,-2,30,-4,-38,38,4,-30,2,1],
     ![0,6,12,-4,-20,-3,3,20,4,-12,-6],
     ![0,-6,-12,4,20,3,-3,-20,-4,12,6],
     ![0,1,2,-30,4,38,-38,-4,30,-2,-1],
     ![0,9,-26,-6,25,12,-12,-25,6,26,-9],
     ![0,-34,9,8,18,17,-17,-18,-8,-9,34],
     ![0,34,-9,-8,-18,-17,17,18,8,9,-34],
     ![0,-9,26,6,-25,-12,12,25,-6,-26,9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 77: ordered column 75, short triple 0, long set 115. -/
theorem accept077 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 77) (B 77)).det = 0 := by
  have hr : A 77 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 77 = ![1,2,9,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel077 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel077 0) = 8 := by decide
    rw [hw]
    decide

private def kernel078 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-26,-8,-34,-16,-9,9,16,34,8,26],
     ![0,24,48,61,8,54,-54,-8,-61,-48,-24],
     ![0,-24,-48,-61,-8,-54,54,8,61,48,24],
     ![0,26,8,34,16,9,-9,-16,-34,-8,-26],
     ![0,-8,61,-2,34,15,-15,-34,2,-61,8],
     ![0,-15,36,-1,6,24,-24,-6,1,-36,15],
     ![0,15,-36,1,-6,-24,24,6,-1,36,-15],
     ![0,8,-61,2,-34,-15,15,34,-2,61,-8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 78: ordered column 75, short triple 0, long set 122. -/
theorem accept078 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 78) (B 78)).det = 0 := by
  have hr : A 78 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 78 = ![1,2,9,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel078 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel078 0) = 44 := by decide
    rw [hw]
    decide

private def kernel079 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-35,7,38,36,34,-34,-36,-38,-7,35],
     ![0,45,24,14,4,-17,17,-4,-14,-24,-45],
     ![0,-45,-24,-14,-4,17,-17,4,14,24,45],
     ![0,35,-7,-38,-36,-34,34,36,38,7,-35],
     ![0,-4,25,21,39,24,-24,-39,-21,-25,4],
     ![0,42,18,27,-30,-32,32,30,-27,-18,-42],
     ![0,-42,-18,-27,30,32,-32,-30,27,18,42],
     ![0,4,-25,-21,-39,-24,24,39,21,25,-4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 79: ordered column 75, short triple 0, long set 149. -/
theorem accept079 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 79) (B 79)).det = 0 := by
  have hr : A 79 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 79 = ![1,2,9,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel079 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel079 0) = 59 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
