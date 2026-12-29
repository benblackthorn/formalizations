module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel170 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,8,-6,2,10,-4,4,-10,-2,6,-8],
     ![0,-21,24,-19,4,16,-16,-4,19,-24,21],
     ![0,21,-24,19,-4,-16,16,4,-19,24,-21],
     ![0,-8,6,-2,-10,4,-4,10,2,-6,8],
     ![0,17,-10,7,2,-14,14,-2,-7,10,-17],
     ![0,14,-16,-2,12,-18,18,-12,2,16,-14],
     ![0,-14,16,2,-12,18,-18,12,-2,-16,14],
     ![0,-17,10,-7,-2,14,-14,2,7,-10,17]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 170: ordered column 94, short triple 0, long set 156. -/
theorem accept170 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 170) (B 170)).det = 0 := by
  have hr : A 170 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 170 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel170 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel170 0) = 66 := by decide
    rw [hw]
    decide

private def kernel171 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,24,26,28,30,10,-10,-30,-28,-26,-24],
     ![0,-30,6,-35,-21,15,-15,21,35,-6,30],
     ![0,30,-6,35,21,-15,15,-21,-35,6,-30],
     ![0,-24,-26,-28,-30,-10,10,30,28,26,24],
     ![0,-4,-8,-1,-5,-9,9,5,1,8,4],
     ![0,20,-4,16,14,-10,10,-14,-16,4,-20],
     ![0,-20,4,-16,-14,10,-10,14,16,-4,20],
     ![0,4,8,1,5,9,-9,-5,-1,-8,-4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 171: ordered column 94, short triple 0, long set 175. -/
theorem accept171 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 171) (B 171)).det = 0 := by
  have hr : A 171 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 171 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel171 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel171 0) = 51 := by decide
    rw [hw]
    decide

private def kernel172 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-4,-8,-12,6,2,-2,-6,12,8,4],
     ![0,5,-12,4,9,14,-3,2,-4,-10,-5],
     ![0,-5,-10,-4,2,-3,14,9,4,-12,5],
     ![0,4,8,12,-6,-2,2,6,-12,-8,-4],
     ![0,-3,-6,2,-1,-4,15,12,-2,-16,3],
     ![0,4,8,12,-6,-2,2,6,-12,-8,-4],
     ![0,-4,-8,-12,6,2,-2,-6,12,8,4],
     ![0,3,-16,-2,12,15,-4,-1,2,-6,-3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 172: ordered column 94, short triple 0, long set 269. -/
theorem accept172 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 172) (B 172)).det = 0 := by
  have hr : A 172 = ![1,3,4,5,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 172 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel172 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel172 0) = 12 := by decide
    rw [hw]
    decide

private def kernel173 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-14,-28,-20,-12,-4,4,12,20,28,14],
     ![11,23,24,14,4,-17,-27,-26,-14,-2,10],
     ![11,10,-2,-14,-26,-27,-17,4,14,24,23],
     ![0,14,28,20,12,4,-4,-12,-20,-28,-14],
     ![11,17,12,-4,-20,-25,-19,-2,4,10,16],
     ![0,14,28,20,12,4,-4,-12,-20,-28,-14],
     ![0,-14,-28,-20,-12,-4,4,12,20,28,14],
     ![11,16,10,4,-2,-19,-25,-20,-4,12,17]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 173: ordered column 94, short triple 0, long set 402. -/
theorem accept173 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 173) (B 173)).det = 0 := by
  have hr : A 173 = ![2,6,7,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 173 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel173 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel173 0) = 57 := by decide
    rw [hw]
    decide

private def kernel174 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,7,-8,-1,6,13,-13,-6,1,8,-7],
     ![0,-6,-12,-7,20,14,-14,-20,7,12,6],
     ![0,6,12,7,-20,-14,14,20,-7,-12,-6],
     ![0,-7,8,1,-6,-13,13,6,-1,-8,7],
     ![0,7,3,-12,-5,2,-2,5,12,-3,-7],
     ![0,-10,2,14,15,5,-5,-15,-14,-2,10],
     ![0,10,-2,-14,-15,-5,5,15,14,2,-10],
     ![0,-7,-3,12,5,-2,2,-5,-12,3,7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 174: ordered column 95, short triple 0, long set 27. -/
theorem accept174 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 174) (B 174)).det = 0 := by
  have hr : A 174 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 174 = ![1,3,8,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel174 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel174 0) = 59 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
