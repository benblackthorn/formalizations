module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel145 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,-6,2,-1,-4,4,1,-2,6,3],
     ![0,-10,2,3,4,5,-5,-4,-3,-2,10],
     ![0,10,-2,-3,-4,-5,5,4,3,2,-10],
     ![0,3,6,-2,1,4,-4,-1,2,-6,-3],
     ![0,-1,9,-3,-4,-5,5,4,3,-9,1],
     ![0,7,3,-1,-5,-9,9,5,1,-3,-7],
     ![0,-7,-3,1,5,9,-9,-5,-1,3,7],
     ![0,1,-9,3,4,5,-5,-4,-3,9,-1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 145: ordered column 91, short triple 0, long set 67. -/
theorem accept145 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 145) (B 145)).det = 0 := by
  have hr : A 145 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 145 = ![1,3,8,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel145 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel145 0) = 24 := by decide
    rw [hw]
    decide

private def kernel146 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,20,-4,27,-30,23,-23,30,-27,4,-20],
     ![0,-3,49,2,32,-15,15,-32,-2,-49,3],
     ![0,3,-49,-2,-32,15,-15,32,2,49,-3],
     ![0,-20,4,-27,30,-23,23,-30,27,-4,20],
     ![0,36,6,31,1,4,-4,-1,-31,-6,-36],
     ![0,12,35,14,26,16,-16,-26,-14,-35,-12],
     ![0,-12,-35,-14,-26,-16,16,26,14,35,12],
     ![0,-36,-6,-31,-1,-4,4,1,31,6,36]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 146: ordered column 91, short triple 0, long set 102. -/
theorem accept146 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 146) (B 146)).det = 0 := by
  have hr : A 146 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 146 = ![1,3,8,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel146 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel146 0) = 16 := by decide
    rw [hw]
    decide

private def kernel147 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,15,8,-10,82,-68,68,-82,10,-8,-15],
     ![0,17,-32,-48,35,-14,14,-35,48,32,-17],
     ![0,-17,32,48,-35,14,-14,35,-48,-32,17],
     ![0,-15,-8,10,-82,68,-68,82,-10,8,15],
     ![0,-28,-34,48,-68,47,-47,68,-48,34,28],
     ![0,-46,51,38,-8,1,-1,8,-38,-51,46],
     ![0,46,-51,-38,8,-1,1,-8,38,51,-46],
     ![0,28,34,-48,68,-47,47,-68,48,-34,-28]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 147: ordered column 91, short triple 0, long set 115. -/
theorem accept147 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 147) (B 147)).det = 0 := by
  have hr : A 147 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 147 = ![1,3,8,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel147 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel147 0) = 63 := by decide
    rw [hw]
    decide

private def kernel148 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,10,-18,20,25,-25,-20,18,-10,6],
     ![0,24,15,-60,8,21,-21,-8,60,-15,-24],
     ![0,-24,-15,60,-8,-21,21,8,-60,15,24],
     ![0,6,-10,18,-20,-25,25,20,-18,10,-6],
     ![0,42,-48,-17,14,34,-34,-14,17,48,-42],
     ![0,3,6,9,-10,-18,18,10,-9,-6,-3],
     ![0,-3,-6,-9,10,18,-18,-10,9,6,3],
     ![0,-42,48,17,-14,-34,34,14,-17,-48,42]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 148: ordered column 91, short triple 0, long set 122. -/
theorem accept148 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 148) (B 148)).det = 0 := by
  have hr : A 148 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 148 = ![1,3,8,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel148 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel148 0) = 54 := by decide
    rw [hw]
    decide

private def kernel149 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-25,-39,2,-56,62,-62,56,-2,39,25],
     ![0,12,-53,25,-51,60,-60,51,-25,53,-12],
     ![0,-12,53,-25,51,-60,60,-51,25,-53,12],
     ![0,25,39,-2,56,-62,62,-56,2,-39,-25],
     ![0,-23,-46,-14,-26,-5,5,26,14,46,23],
     ![0,18,-30,65,-60,46,-46,60,-65,30,-18],
     ![0,-18,30,-65,60,-46,46,-60,65,-30,18],
     ![0,23,46,14,26,5,-5,-26,-14,-46,-23]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 149: ordered column 91, short triple 0, long set 149. -/
theorem accept149 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 149) (B 149)).det = 0 := by
  have hr : A 149 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 149 = ![1,3,8,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel149 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel149 0) = 55 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
