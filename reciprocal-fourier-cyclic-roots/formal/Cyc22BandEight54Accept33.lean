module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel165 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-8,-5,-13,-10,4,-4,10,13,5,8],
     ![0,10,-2,8,7,-5,5,-7,-8,2,-10],
     ![0,-10,2,-8,-7,5,-5,7,8,-2,10],
     ![0,8,5,13,10,-4,4,-10,-13,-5,-8],
     ![0,-6,10,-7,-2,14,-14,2,7,-10,6],
     ![0,-3,5,-9,-1,7,-7,1,9,-5,3],
     ![0,3,-5,9,1,-7,7,-1,-9,5,-3],
     ![0,6,-10,7,2,-14,14,-2,-7,10,-6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 165: ordered column 94, short triple 0, long set 67. -/
theorem accept165 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 165) (B 165)).det = 0 := by
  have hr : A 165 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 165 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel165 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel165 0) = 5 := by decide
    rw [hw]
    decide

private def kernel166 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,-20,-8,26,-6,6,-26,8,20,10],
     ![0,-48,-19,32,6,-9,9,-6,-32,19,48],
     ![0,48,19,-32,-6,9,-9,6,32,-19,-48],
     ![0,10,20,8,-26,6,-6,26,-8,-20,-10],
     ![0,20,29,-6,-52,-21,21,52,6,-29,-20],
     ![0,10,-2,-36,18,28,-28,-18,36,2,-10],
     ![0,-10,2,36,-18,-28,28,18,-36,-2,10],
     ![0,-20,-29,6,52,21,-21,-52,-6,29,20]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 166: ordered column 94, short triple 0, long set 102. -/
theorem accept166 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 166) (B 166)).det = 0 := by
  have hr : A 166 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 166 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel166 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel166 0) = 8 := by decide
    rw [hw]
    decide

private def kernel167 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-2,-26,-6,-8,-32,32,8,6,26,2],
     ![0,8,5,-9,-12,-15,15,12,9,-5,-8],
     ![0,-8,-5,9,12,15,-15,-12,-9,5,8],
     ![0,2,26,6,8,32,-32,-8,-6,-26,-2],
     ![0,4,-25,1,-6,9,-9,6,-1,25,-4],
     ![0,-20,4,-38,-14,-12,12,14,38,-4,20],
     ![0,20,-4,38,14,12,-12,-14,-38,4,-20],
     ![0,-4,25,-1,6,-9,9,-6,1,-25,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 167: ordered column 94, short triple 0, long set 115. -/
theorem accept167 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 167) (B 167)).det = 0 := by
  have hr : A 167 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 167 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel167 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel167 0) = 30 := by decide
    rw [hw]
    decide

private def kernel168 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,36,-16,-24,12,26,-26,-12,24,16,-36],
     ![0,-1,9,-3,7,-5,5,-7,3,-9,1],
     ![0,1,-9,3,-7,5,-5,7,-3,9,-1],
     ![0,-36,16,24,-12,-26,26,12,-24,-16,36],
     ![0,-17,-1,37,-13,-19,19,13,-37,1,17],
     ![0,8,-6,-20,10,-4,4,-10,20,6,-8],
     ![0,-8,6,20,-10,4,-4,10,-20,-6,8],
     ![0,17,1,-37,13,19,-19,-13,37,-1,-17]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 168: ordered column 94, short triple 0, long set 122. -/
theorem accept168 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 168) (B 168)).det = 0 := by
  have hr : A 168 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 168 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel168 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel168 0) = 42 := by decide
    rw [hw]
    decide

private def kernel169 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-4,-8,10,28,2,-2,-28,-10,8,4],
     ![0,-17,10,15,31,14,-14,-31,-15,-10,17],
     ![0,17,-10,-15,-31,-14,14,31,15,10,-17],
     ![0,4,8,-10,-28,-2,2,28,10,-8,-4],
     ![0,19,16,13,-1,-4,4,1,-13,-16,-19],
     ![0,26,30,12,16,-2,2,-16,-12,-30,-26],
     ![0,-26,-30,-12,-16,2,-2,16,12,30,26],
     ![0,-19,-16,-13,1,4,-4,-1,13,16,19]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 169: ordered column 94, short triple 0, long set 149. -/
theorem accept169 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 169) (B 169)).det = 0 := by
  have hr : A 169 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 169 = ![1,3,8,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel169 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel169 0) = 38 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
