module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel065 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,2,-8,-7,5,-5,7,8,-2,10],
     ![0,-6,10,4,-2,3,-3,2,-4,-10,6],
     ![0,6,-10,-4,2,-3,3,-2,4,10,-6],
     ![0,10,-2,8,7,-5,5,-7,-8,2,-10],
     ![0,3,-5,9,1,-7,7,-1,-9,5,-3],
     ![0,-16,12,-4,-9,8,-8,9,4,-12,16],
     ![0,16,-12,4,9,-8,8,-9,-4,12,-16],
     ![0,-3,5,-9,-1,7,-7,1,9,-5,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 65: ordered column 74, short triple 0, long set 67. -/
theorem accept065 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 65) (B 65)).det = 0 := by
  have hr : A 65 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 65 = ![1,2,9,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel065 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel065 0) = 7 := by decide
    rw [hw]
    decide

private def kernel066 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,30,27,-53,21,-26,26,-21,53,-27,-30],
     ![0,-48,14,21,-16,-42,42,16,-21,-14,48],
     ![0,48,-14,-21,16,42,-42,-16,21,14,-48],
     ![0,-30,-27,53,-21,26,-26,21,-53,27,30],
     ![0,-53,-18,50,-14,-1,1,14,-50,18,53],
     ![0,-7,-25,12,-6,20,-20,6,-12,25,7],
     ![0,7,25,-12,6,-20,20,-6,12,-25,-7],
     ![0,53,18,-50,14,1,-1,-14,50,-18,-53]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 66: ordered column 74, short triple 0, long set 102. -/
theorem accept066 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 66) (B 66)).det = 0 := by
  have hr : A 66 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 66 = ![1,2,9,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel066 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel066 0) = 39 := by decide
    rw [hw]
    decide

private def kernel067 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,12,-26,-9,-25,25,9,26,-12,-6],
     ![0,8,-17,-9,-34,18,-18,34,9,17,-8],
     ![0,-8,17,9,34,-18,18,-34,-9,-17,8],
     ![0,-6,-12,26,9,25,-25,-9,-26,12,6],
     ![0,-4,3,-12,6,-20,20,-6,12,-3,4],
     ![0,-30,-38,-2,1,4,-4,-1,2,38,30],
     ![0,30,38,2,-1,-4,4,1,-2,-38,-30],
     ![0,4,-3,12,-6,20,-20,6,-12,3,-4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 67: ordered column 74, short triple 0, long set 115. -/
theorem accept067 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 67) (B 67)).det = 0 := by
  have hr : A 67 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 67 = ![1,2,9,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel067 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel067 0) = 13 := by decide
    rw [hw]
    decide

private def kernel068 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,15,61,8,-34,34,-8,-61,-15,-2],
     ![0,-1,-24,-36,-15,6,-6,15,36,24,1],
     ![0,1,24,36,15,-6,6,-15,-36,-24,-1],
     ![0,-2,-15,-61,-8,34,-34,8,61,15,2],
     ![0,61,-54,-48,24,8,-8,-24,48,54,-61],
     ![0,34,-9,-8,26,16,-16,-26,8,9,-34],
     ![0,-34,9,8,-26,-16,16,26,-8,-9,34],
     ![0,-61,54,48,-24,-8,8,24,-48,-54,61]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 68: ordered column 74, short triple 0, long set 122. -/
theorem accept068 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 68) (B 68)).det = 0 := by
  have hr : A 68 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 68 = ![1,2,9,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel068 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel068 0) = 32 := by decide
    rw [hw]
    decide

private def kernel069 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-21,24,25,4,-39,39,-4,-25,-24,21],
     ![0,27,32,-18,42,-30,30,-42,18,-32,-27],
     ![0,-27,-32,18,-42,30,-30,42,-18,32,27],
     ![0,21,-24,-25,-4,39,-39,4,25,24,-21],
     ![0,14,17,-24,45,4,-4,-45,24,-17,-14],
     ![0,-38,34,7,35,-36,36,-35,-7,-34,38],
     ![0,38,-34,-7,-35,36,-36,35,7,34,-38],
     ![0,-14,-17,24,-45,-4,4,45,-24,17,14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 69: ordered column 74, short triple 0, long set 149. -/
theorem accept069 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 69) (B 69)).det = 0 := by
  have hr : A 69 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 69 = ![1,2,9,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel069 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel069 0) = 50 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
