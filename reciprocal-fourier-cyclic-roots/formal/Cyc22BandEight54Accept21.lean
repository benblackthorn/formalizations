module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel105 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,5,10,15,-2,14,-14,2,-15,-10,-5],
     ![0,2,-7,-5,-3,-12,12,3,5,7,-2],
     ![0,-2,7,5,3,12,-12,-3,-5,-7,2],
     ![0,-5,-10,-15,2,-14,14,-2,15,10,5],
     ![0,1,2,-8,15,-6,6,-15,8,-2,-1],
     ![0,-14,5,2,-1,-4,4,1,-2,-5,14],
     ![0,14,-5,-2,1,4,-4,-1,2,5,-14],
     ![0,-1,-2,8,-15,6,-6,15,-8,2,1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 105: ordered column 84, short triple 0, long set 67. -/
theorem accept105 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 105) (B 105)).det = 0 := by
  have hr : A 105 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 105 = ![1,3,8,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel105 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel105 0) = 16 := by decide
    rw [hw]
    decide

private def kernel106 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,20,-15,-17,25,23,-23,-25,17,15,-20],
     ![0,30,-6,-20,-12,-4,4,12,20,6,-30],
     ![0,-30,6,20,12,4,-4,-12,-20,-6,30],
     ![0,-20,15,17,-25,-23,23,25,-17,-15,20],
     ![0,4,-25,1,5,-13,13,-5,-1,25,-4],
     ![0,10,20,-36,-4,28,-28,4,36,-20,-10],
     ![0,-10,-20,36,4,-28,28,-4,-36,20,10],
     ![0,-4,25,-1,-5,13,-13,5,1,-25,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 106: ordered column 84, short triple 0, long set 102. -/
theorem accept106 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 106) (B 106)).det = 0 := by
  have hr : A 106 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 106 = ![1,3,8,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel106 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel106 0) = 41 := by decide
    rw [hw]
    decide

private def kernel107 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,15,-3,-32,-28,-13,13,28,32,3,-15],
     ![0,6,-10,40,2,-14,14,-2,-40,10,-6],
     ![0,-6,10,-40,-2,14,-14,2,40,-10,6],
     ![0,-15,3,32,28,13,-13,-28,-32,-3,15],
     ![0,25,-5,-2,34,15,-15,-34,2,5,-25],
     ![0,-20,-40,6,30,-12,12,-30,-6,40,20],
     ![0,20,40,-6,-30,12,-12,30,6,-40,-20],
     ![0,-25,5,2,-34,-15,15,34,-2,-5,25]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 107: ordered column 84, short triple 0, long set 115. -/
theorem accept107 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 107) (B 107)).det = 0 := by
  have hr : A 107 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 107 = ![1,3,8,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel107 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel107 0) = 55 := by decide
    rw [hw]
    decide

private def kernel108 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,5,-12,-7,-24,3,-3,24,7,12,-5],
     ![0,24,-18,-16,-14,-12,12,14,16,18,-24],
     ![0,-24,18,16,14,12,-12,-14,-16,-18,24],
     ![0,-5,12,7,24,-3,3,-24,-7,-12,5],
     ![0,-21,-20,3,4,-17,17,-4,-3,20,21],
     ![0,-14,-28,-20,10,-4,4,-10,20,28,14],
     ![0,14,28,20,-10,4,-4,10,-20,-28,-14],
     ![0,21,20,-3,-4,17,-17,4,3,-20,-21]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 108: ordered column 84, short triple 0, long set 122. -/
theorem accept108 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 108) (B 108)).det = 0 := by
  have hr : A 108 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 108 = ![1,3,8,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel108 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel108 0) = 2 := by decide
    rw [hw]
    decide

private def kernel109 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,5,2,10,7,-7,-10,-2,-5,3],
     ![0,12,24,14,-40,-28,28,40,-14,-24,-12],
     ![0,-12,-24,-14,40,28,-28,-40,14,24,12],
     ![0,3,-5,-2,-10,-7,7,10,2,5,-3],
     ![0,17,1,-26,-20,-3,3,20,26,-1,-17],
     ![0,48,30,-10,-6,-2,2,6,10,-30,-48],
     ![0,-48,-30,10,6,2,-2,-6,-10,30,48],
     ![0,-17,-1,26,20,3,-3,-20,-26,1,17]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 109: ordered column 84, short triple 0, long set 149. -/
theorem accept109 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 109) (B 109)).det = 0 := by
  have hr : A 109 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 109 = ![1,3,8,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel109 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel109 0) = 29 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
