module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel265 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-11,-13,-26,5,-8,12,21,8,17,4,-9],
     ![-11,-10,13,25,4,38,-5,-4,-3,-35,-12],
     ![-11,-12,-35,-3,-4,-5,38,4,25,13,-10],
     ![-11,-9,4,17,8,21,12,-8,5,-26,-13],
     ![0,29,25,-1,6,-9,-35,-6,-21,-14,26],
     ![0,9,29,-6,14,1,-23,-3,-16,-18,13],
     ![0,13,-18,-16,-3,-23,1,14,-6,29,9],
     ![0,26,-14,-21,-6,-35,-9,6,-1,25,29]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 265: ordered column 75, short triple 1, long set 402. -/
theorem accept265 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 265) (B 265)).det = 0 := by
  have hr : A 265 = ![2,6,7,8,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 265 = ![1,2,9,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel265 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel265 0) = 13 := by decide
    rw [hw]
    decide

private def kernel266 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-11,-9,-7,6,-3,10,12,3,5,-4,-2],
     ![0,-1,-2,-3,-4,6,-6,4,3,2,1],
     ![0,1,2,3,4,-6,6,-4,-3,-2,-1],
     ![-11,-2,-4,5,3,12,10,-3,6,-7,-9],
     ![11,-2,-4,-6,-8,1,-12,8,6,4,2],
     ![0,6,12,-4,2,-3,-8,-2,-7,-1,5],
     ![0,5,-1,-7,-2,-8,-3,2,-4,12,6],
     ![11,2,4,6,8,-12,1,-8,-6,-4,-2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 266: ordered column 76, short triple 1, long set 124. -/
theorem accept266 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 266) (B 266)).det = 0 := by
  have hr : A 266 = ![0,2,5,7,8,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 266 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel266 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel266 0) = 13 := by decide
    rw [hw]
    decide

private def kernel267 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![22,-6,-12,15,-13,-8,8,-9,7,1,-5],
     ![0,3,-5,20,1,-18,18,-1,-20,5,-3],
     ![0,-3,5,-20,-1,18,-18,1,20,-5,3],
     ![22,-5,1,7,-9,8,-8,-13,15,-12,-6],
     ![0,17,-32,-4,24,-25,3,20,-7,10,-6],
     ![11,4,-3,1,16,-13,-20,17,-1,-19,7],
     ![11,7,-19,-1,17,-20,-13,16,1,-3,4],
     ![0,-6,10,-7,20,3,-25,24,-4,-32,17]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 267: ordered column 76, short triple 1, long set 224. -/
theorem accept267 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 267) (B 267)).det = 0 := by
  have hr : A 267 = ![1,2,3,6,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 267 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel267 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel267 0) = 46 := by decide
    rw [hw]
    decide

private def kernel268 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-4,-8,-1,-5,2,-2,5,1,8,4],
     ![0,-6,-1,4,9,3,-3,-9,-4,1,6],
     ![0,6,1,-4,-9,-3,3,9,4,-1,-6],
     ![0,4,8,1,5,-2,2,-5,-1,-8,-4],
     ![0,-7,-14,-10,-6,-2,2,6,10,14,7],
     ![0,16,21,15,9,3,-3,-9,-15,-21,-16],
     ![0,-13,-15,-6,3,1,-1,-3,6,15,13],
     ![0,4,8,1,-6,-2,2,6,-1,-8,-4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 268: ordered column 77, short triple 0, long set 27. -/
theorem accept268 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 268) (B 268)).det = 0 := by
  have hr : A 268 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 268 = ![1,3,8,10,0,1,2,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel268 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel268 0) = 10 := by decide
    rw [hw]
    decide

private def kernel269 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,5,-12,-7,-2,-8,8,2,7,12,-5],
     ![0,2,15,-5,-3,10,-10,3,5,-15,-2],
     ![0,-2,-15,5,3,-10,10,-3,-5,15,2],
     ![0,-5,12,7,2,8,-8,-2,-7,-12,5],
     ![0,-8,6,-24,-10,15,-15,10,24,-6,8],
     ![0,-8,17,9,12,15,-15,-12,-9,-17,8],
     ![0,15,-25,1,5,-13,13,-5,-1,25,-15],
     ![0,1,2,14,-7,-17,17,7,-14,-2,-1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 269: ordered column 78, short triple 0, long set 27. -/
theorem accept269 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 269) (B 269)).det = 0 := by
  have hr : A 269 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 269 = ![1,3,8,10,0,1,3,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel269 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel269 0) = 10 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
