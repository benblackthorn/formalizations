module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel085 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,5,-1,15,-2,3,-3,2,-15,1,-5],
     ![0,-8,-5,9,-10,-7,7,10,-9,5,8],
     ![0,8,5,-9,10,7,-7,-10,9,-5,-8],
     ![0,-5,1,-15,2,-3,3,-2,15,-1,5],
     ![0,-5,1,7,2,-14,14,-2,-7,-1,5],
     ![0,4,-3,-10,5,-2,2,-5,10,3,-4],
     ![0,-4,3,10,-5,2,-2,5,-10,-3,4],
     ![0,5,-1,-7,-2,14,-14,2,7,1,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 85: ordered column 76, short triple 0, long set 67. -/
theorem accept085 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 85) (B 85)).det = 0 := by
  have hr : A 85 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 85 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel085 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel085 0) = 52 := by decide
    rw [hw]
    decide

private def kernel086 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-26,-52,-12,61,46,-46,-61,12,52,26],
     ![0,-53,-62,6,52,43,-43,-52,-6,62,53],
     ![0,53,62,-6,-52,-43,43,52,6,-62,-53],
     ![0,26,52,12,-61,-46,46,61,-12,-52,-26],
     ![0,70,30,-65,-72,-35,35,72,65,-30,-70],
     ![0,65,53,-14,-15,-16,16,15,14,-53,-65],
     ![0,-65,-53,14,15,16,-16,-15,-14,53,65],
     ![0,-70,-30,65,72,35,-35,-72,-65,30,70]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 86: ordered column 76, short triple 0, long set 102. -/
theorem accept086 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 86) (B 86)).det = 0 := by
  have hr : A 86 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 86 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel086 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel086 0) = 13 := by decide
    rw [hw]
    decide

private def kernel087 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,-28,2,-1,18,-18,1,-2,28,3],
     ![0,-26,3,10,6,-20,20,-6,-10,-3,26],
     ![0,26,-3,-10,-6,20,-20,6,10,3,-26],
     ![0,3,28,-2,1,-18,18,-1,2,-28,-3],
     ![0,25,6,-24,-10,4,-4,10,24,-6,-25],
     ![0,2,-7,-5,-14,10,-10,14,5,7,-2],
     ![0,-2,7,5,14,-10,10,-14,-5,-7,2],
     ![0,-25,-6,24,10,-4,4,-10,-24,6,25]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 87: ordered column 76, short triple 0, long set 115. -/
theorem accept087 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 87) (B 87)).det = 0 := by
  have hr : A 87 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 87 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel087 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel087 0) = 57 := by decide
    rw [hw]
    decide

private def kernel088 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,9,8,18,-5,5,-18,-8,-9,-10],
     ![0,-5,12,-4,2,8,-8,-2,4,-12,5],
     ![0,5,-12,4,-2,-8,8,2,-4,12,-5],
     ![0,-10,-9,-8,-18,5,-5,18,8,9,10],
     ![0,12,2,14,4,5,-5,-4,-14,-2,-12],
     ![0,-3,16,2,-1,18,-18,1,-2,-16,3],
     ![0,3,-16,-2,1,-18,18,-1,2,16,-3],
     ![0,-12,-2,-14,-4,-5,5,4,14,2,12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 88: ordered column 76, short triple 0, long set 122. -/
theorem accept088 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 88) (B 88)).det = 0 := by
  have hr : A 88 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 88 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel088 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel088 0) = 58 := by decide
    rw [hw]
    decide

private def kernel089 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,-12,26,-24,25,-25,24,-26,12,6],
     ![0,-8,-27,-24,-21,4,-4,21,24,27,8],
     ![0,8,27,24,21,-4,4,-21,-24,-27,-8],
     ![0,6,12,-26,24,-25,25,-24,26,-12,-6],
     ![0,-5,-43,-26,-42,8,-8,42,26,43,5],
     ![0,4,8,45,-17,9,-9,17,-45,-8,-4],
     ![0,-4,-8,-45,17,-9,9,-17,45,8,4],
     ![0,5,43,26,42,-8,8,-42,-26,-43,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 89: ordered column 76, short triple 0, long set 149. -/
theorem accept089 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 89) (B 89)).det = 0 := by
  have hr : A 89 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 89 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel089 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel089 0) = 65 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
