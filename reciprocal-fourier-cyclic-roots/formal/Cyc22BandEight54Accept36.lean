module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel180 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-48,14,-34,17,-42,42,-17,34,-14,48],
     ![0,-6,10,-18,9,3,-3,-9,18,-10,6],
     ![0,6,-10,18,-9,-3,3,9,-18,10,-6],
     ![0,48,-14,34,-17,42,-42,17,-34,14,-48],
     ![0,-15,-8,21,-60,24,-24,60,-21,8,15],
     ![0,-10,-20,25,-18,-6,6,18,-25,20,10],
     ![0,10,20,-25,18,6,-6,-18,25,-20,-10],
     ![0,15,8,-21,60,-24,24,-60,21,-8,-15]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 180: ordered column 95, short triple 0, long set 122. -/
theorem accept180 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 180) (B 180)).det = 0 := by
  have hr : A 180 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 180 = ![1,3,8,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel180 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel180 0) = 58 := by decide
    rw [hw]
    decide

private def kernel181 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-46,-26,5,14,23,-23,-14,-5,26,46],
     ![0,30,60,46,65,18,-18,-65,-46,-60,-30],
     ![0,-30,-60,-46,-65,-18,18,65,46,60,30],
     ![0,46,26,-5,-14,-23,23,14,5,-26,-46],
     ![0,53,51,60,25,12,-12,-25,-60,-51,-53],
     ![0,39,56,62,2,-25,25,-2,-62,-56,-39],
     ![0,-39,-56,-62,-2,25,-25,2,62,56,39],
     ![0,-53,-51,-60,-25,-12,12,25,60,51,53]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 181: ordered column 95, short triple 0, long set 149. -/
theorem accept181 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 181) (B 181)).det = 0 := by
  have hr : A 181 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 181 = ![1,3,8,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel181 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel181 0) = 48 := by decide
    rw [hw]
    decide

private def kernel182 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-18,-3,12,-6,20,-20,6,-12,3,18],
     ![0,28,-21,51,-20,30,-30,20,-51,21,-28],
     ![0,-28,21,-51,20,-30,30,-20,51,-21,28],
     ![0,18,3,-12,6,-20,20,-6,12,-3,-18],
     ![0,4,30,12,5,9,-9,-5,-12,-30,-4],
     ![0,10,-2,30,-37,28,-28,37,-30,2,-10],
     ![0,-10,2,-30,37,-28,28,-37,30,-2,10],
     ![0,-4,-30,-12,-5,-9,9,5,12,30,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 182: ordered column 95, short triple 0, long set 156. -/
theorem accept182 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 182) (B 182)).det = 0 := by
  have hr : A 182 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 182 = ![1,3,8,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel182 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel182 0) = 43 := by decide
    rw [hw]
    decide

private def kernel183 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,1,-9,14,-18,16,-16,18,-14,9,-1],
     ![0,-4,-8,32,-38,35,-35,38,-32,8,4],
     ![0,4,8,-32,38,-35,35,-38,32,-8,-4],
     ![0,-1,9,-14,18,-16,16,-18,14,-9,1],
     ![0,12,2,-19,15,5,-5,-15,19,-2,-12],
     ![0,8,-17,24,-23,18,-18,23,-24,17,-8],
     ![0,-8,17,-24,23,-18,18,-23,24,-17,8],
     ![0,-12,-2,19,-15,-5,5,15,-19,2,12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 183: ordered column 95, short triple 0, long set 175. -/
theorem accept183 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 183) (B 183)).det = 0 := by
  have hr : A 183 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 183 = ![1,3,8,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel183 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel183 0) = 28 := by decide
    rw [hw]
    decide

private def kernel184 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-8,-5,-2,-10,15,-15,10,2,5,8],
     ![0,12,13,3,4,-6,6,-4,-3,-13,-12],
     ![0,-18,-3,-10,16,-2,2,-16,10,3,18],
     ![0,14,-5,9,-10,-7,7,10,-9,5,-14],
     ![0,4,8,1,-6,9,-9,6,-1,-8,-4],
     ![0,-18,-3,-10,16,-2,2,-16,10,3,18],
     ![0,9,-15,16,-8,12,-12,8,-16,15,-9],
     ![0,5,10,-7,-2,-19,19,2,7,-10,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 184: ordered column 0, short triple 0, long set 27. -/
theorem accept184 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 184) (B 184)).det = 0 := by
  have hr : A 184 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 184 = ![0,1,2,8,0,1,3,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel184 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel184 0) = 51 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
