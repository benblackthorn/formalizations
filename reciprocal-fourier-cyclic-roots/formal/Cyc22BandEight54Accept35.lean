module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel175 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,10,4,9,3,-3,-9,-4,-10,6],
     ![0,-9,-18,6,8,-1,1,-8,-6,18,9],
     ![0,9,18,-6,-8,1,-1,8,6,-18,-9],
     ![0,6,-10,-4,-9,-3,3,9,4,10,-6],
     ![0,-6,10,4,9,3,-3,-9,-4,-10,6],
     ![0,-4,-8,-23,-16,-9,9,16,23,8,4],
     ![0,4,8,23,16,9,-9,-16,-23,-8,-4],
     ![0,6,-10,-4,-9,-3,3,9,4,10,-6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 175: ordered column 95, short triple 0, long set 47. -/
theorem accept175 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 175) (B 175)).det = 0 := by
  have hr : A 175 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 175 = ![1,3,8,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel175 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel175 0) = 10 := by decide
    rw [hw]
    decide

private def kernel176 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,9,7,5,14,-10,10,-14,-5,-7,-9],
     ![0,-3,5,-9,-12,7,-7,12,9,-5,3],
     ![0,3,-5,9,12,-7,7,-12,-9,5,-3],
     ![0,-9,-7,-5,-14,10,-10,14,5,7,9],
     ![0,-13,7,-6,3,1,-1,-3,6,-7,13],
     ![0,6,12,-4,2,-3,3,-2,4,-12,-6],
     ![0,-6,-12,4,-2,3,-3,2,-4,12,6],
     ![0,13,-7,6,-3,-1,1,3,-6,7,-13]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 176: ordered column 95, short triple 0, long set 60. -/
theorem accept176 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 176) (B 176)).det = 0 := by
  have hr : A 176 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 176 = ![1,3,8,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel176 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel176 0) = 37 := by decide
    rw [hw]
    decide

private def kernel177 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,9,-4,5,3,1,-1,-3,-5,4,-9],
     ![0,-3,5,-9,-1,7,-7,1,9,-5,3],
     ![0,3,-5,9,1,-7,7,-1,-9,5,-3],
     ![0,-9,4,-5,-3,-1,1,3,5,-4,9],
     ![0,-2,-4,5,3,-10,10,-3,-5,4,2],
     ![0,6,1,-4,2,-3,3,-2,4,-1,-6],
     ![0,-6,-1,4,-2,3,-3,2,-4,1,6],
     ![0,2,4,-5,-3,10,-10,3,5,-4,-2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 177: ordered column 95, short triple 0, long set 67. -/
theorem accept177 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 177) (B 177)).det = 0 := by
  have hr : A 177 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 177 = ![1,3,8,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel177 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel177 0) = 46 := by decide
    rw [hw]
    decide

private def kernel178 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,1,-4,-31,-36,36,31,4,-1,-6],
     ![0,-35,-26,16,14,12,-12,-14,-16,26,35],
     ![0,35,26,-16,-14,-12,12,14,16,-26,-35],
     ![0,-6,-1,4,31,36,-36,-31,-4,1,6],
     ![0,-49,-32,-15,2,-3,3,-2,15,32,49],
     ![0,4,30,23,27,20,-20,-27,-23,-30,-4],
     ![0,-4,-30,-23,-27,-20,20,27,23,30,4],
     ![0,49,32,15,-2,3,-3,2,-15,-32,-49]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 178: ordered column 95, short triple 0, long set 102. -/
theorem accept178 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 178) (B 178)).det = 0 := by
  have hr : A 178 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 178 = ![1,3,8,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel178 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel178 0) = 45 := by decide
    rw [hw]
    decide

private def kernel179 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-34,-68,-47,-48,28,-28,48,47,68,34],
     ![0,-51,8,1,38,-46,46,-38,-1,-8,51],
     ![0,51,-8,-1,-38,46,-46,38,1,8,-51],
     ![0,34,68,47,48,-28,28,-48,-47,-68,-34],
     ![0,32,-35,-14,-48,17,-17,48,14,35,-32],
     ![0,-8,-82,-68,-10,15,-15,10,68,82,8],
     ![0,8,82,68,10,-15,15,-10,-68,-82,-8],
     ![0,-32,35,14,48,-17,17,-48,-14,-35,32]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 179: ordered column 95, short triple 0, long set 115. -/
theorem accept179 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 179) (B 179)).det = 0 := by
  have hr : A 179 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 179 = ![1,3,8,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel179 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel179 0) = 2 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
