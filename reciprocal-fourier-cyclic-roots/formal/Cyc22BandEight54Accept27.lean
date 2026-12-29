module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel135 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,4,-5,-3,10,-10,3,5,-4,-2],
     ![0,14,-5,-2,1,-7,7,-1,2,5,-14],
     ![0,-14,5,2,-1,7,-7,1,-2,-5,14],
     ![0,-2,-4,5,3,-10,10,-3,-5,4,2],
     ![0,3,-5,-2,1,15,-15,-1,2,5,-3],
     ![0,-7,8,-10,5,9,-9,-5,10,-8,7],
     ![0,7,-8,10,-5,-9,9,5,-10,8,-7],
     ![0,-3,5,2,-1,-15,15,1,-2,-5,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 135: ordered column 90, short triple 0, long set 67. -/
theorem accept135 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 135) (B 135)).det = 0 := by
  have hr : A 135 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 135 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel135 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel135 0) = 29 := by decide
    rw [hw]
    decide

private def kernel136 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,16,65,15,53,14,-14,-53,-15,-65,-16],
     ![0,35,70,72,30,65,-65,-30,-72,-70,-35],
     ![0,-35,-70,-72,-30,-65,65,30,72,70,35],
     ![0,-16,-65,-15,-53,-14,14,53,15,65,16],
     ![0,46,26,61,52,-12,12,-52,-61,-26,-46],
     ![0,43,53,52,62,6,-6,-62,-52,-53,-43],
     ![0,-43,-53,-52,-62,-6,6,62,52,53,43],
     ![0,-46,-26,-61,-52,12,-12,52,61,26,46]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 136: ordered column 90, short triple 0, long set 102. -/
theorem accept136 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 136) (B 136)).det = 0 := by
  have hr : A 136 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 136 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel136 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel136 0) = 7 := by decide
    rw [hw]
    decide

private def kernel137 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,2,14,-7,5,-5,7,-14,-2,10],
     ![0,-4,25,10,6,24,-24,-6,-10,-25,4],
     ![0,4,-25,-10,-6,-24,24,6,10,25,-4],
     ![0,10,-2,-14,7,-5,5,-7,14,2,-10],
     ![0,18,3,-1,28,2,-2,-28,1,-3,-18],
     ![0,-20,26,6,-3,10,-10,3,-6,-26,20],
     ![0,20,-26,-6,3,-10,10,-3,6,26,-20],
     ![0,-18,-3,1,-28,-2,2,28,-1,3,18]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 137: ordered column 90, short triple 0, long set 115. -/
theorem accept137 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 137) (B 137)).det = 0 := by
  have hr : A 137 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 137 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel137 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel137 0) = 18 := by decide
    rw [hw]
    decide

private def kernel138 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-18,-3,1,16,-2,2,-16,-1,3,18],
     ![0,-5,12,-4,2,-14,14,-2,4,-12,5],
     ![0,5,-12,4,-2,14,-14,2,-4,12,-5],
     ![0,18,3,-1,-16,2,-2,16,1,-3,-18],
     ![0,-5,-10,18,-9,8,-8,9,-18,10,5],
     ![0,8,5,2,-12,-4,4,12,-2,-5,-8],
     ![0,-8,-5,-2,12,4,-4,-12,2,5,8],
     ![0,5,10,-18,9,-8,8,-9,18,-10,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 138: ordered column 90, short triple 0, long set 122. -/
theorem accept138 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 138) (B 138)).det = 0 := by
  have hr : A 138 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 138 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel138 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel138 0) = 5 := by decide
    rw [hw]
    decide

private def kernel139 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-9,4,17,8,-45,45,-8,-17,-4,9],
     ![0,-8,-5,42,-43,26,-26,43,-42,5,8],
     ![0,8,5,-42,43,-26,26,-43,42,-5,-8],
     ![0,9,-4,-17,-8,45,-45,8,17,4,-9],
     ![0,25,6,-24,12,26,-26,-12,24,-6,-25],
     ![0,4,8,-21,27,-24,24,-27,21,-8,-4],
     ![0,-4,-8,21,-27,24,-24,27,-21,8,4],
     ![0,-25,-6,24,-12,-26,26,12,-24,6,25]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 139: ordered column 90, short triple 0, long set 149. -/
theorem accept139 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 139) (B 139)).det = 0 := by
  have hr : A 139 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 139 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel139 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel139 0) = 45 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
