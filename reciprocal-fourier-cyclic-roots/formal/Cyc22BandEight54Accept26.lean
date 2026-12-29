module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel130 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,-10,-4,2,-14,14,-2,4,10,-6],
     ![0,-2,-4,5,-8,-10,10,8,-5,4,2],
     ![0,2,4,-5,8,10,-10,-8,5,-4,-2],
     ![0,-6,10,4,-2,14,-14,2,-4,-10,6],
     ![0,-18,8,-10,-6,-2,2,6,10,-8,18],
     ![0,-10,2,3,4,-6,6,-4,-3,-2,10],
     ![0,10,-2,-3,-4,6,-6,4,3,2,-10],
     ![0,18,-8,10,6,2,-2,-6,-10,8,-18]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 130: ordered column 89, short triple 0, long set 156. -/
theorem accept130 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 130) (B 130)).det = 0 := by
  have hr : A 130 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 130 = ![1,3,8,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel130 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel130 0) = 24 := by decide
    rw [hw]
    decide

private def kernel131 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,36,-16,-24,12,26,-26,-12,24,16,-36],
     ![0,10,-2,-3,-4,6,-6,4,3,2,-10],
     ![0,-10,2,3,4,-6,6,-4,-3,-2,10],
     ![0,-36,16,24,-12,-26,26,12,-24,-16,36],
     ![0,2,4,-16,8,10,-10,-8,16,-4,-2],
     ![0,-38,12,29,-20,-14,14,20,-29,-12,38],
     ![0,38,-12,-29,20,14,-14,-20,29,12,-38],
     ![0,-2,-4,16,-8,-10,10,8,-16,4,2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 131: ordered column 89, short triple 0, long set 175. -/
theorem accept131 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 131) (B 131)).det = 0 := by
  have hr : A 131 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 131 = ![1,3,8,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel131 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel131 0) = 42 := by decide
    rw [hw]
    decide

private def kernel132 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,9,8,7,6,-6,-7,-8,-9,1],
     ![0,-7,-14,1,5,-2,2,-5,-1,14,7],
     ![0,7,14,-1,-5,2,-2,5,1,-14,-7],
     ![0,1,-9,-8,-7,-6,6,7,8,9,-1],
     ![0,-7,-14,1,5,-2,2,-5,-1,14,7],
     ![0,9,-15,16,14,-10,10,-14,-16,15,-9],
     ![0,-9,15,-16,-14,10,-10,14,16,-15,9],
     ![0,7,14,-1,-5,2,-2,5,1,-14,-7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 132: ordered column 90, short triple 0, long set 27. -/
theorem accept132 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 132) (B 132)).det = 0 := by
  have hr : A 132 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 132 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel132 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel132 0) = 23 := by decide
    rw [hw]
    decide

private def kernel133 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,-10,7,2,-3,3,-2,-7,10,-6],
     ![0,-13,7,-6,3,12,-12,-3,6,-7,13],
     ![0,13,-7,6,-3,-12,12,3,-6,7,-13],
     ![0,-6,10,-7,-2,3,-3,2,7,-10,6],
     ![0,-2,-4,5,3,1,-1,-3,-5,4,2],
     ![0,1,-9,3,4,-6,6,-4,-3,9,-1],
     ![0,-1,9,-3,-4,6,-6,4,3,-9,1],
     ![0,2,4,-5,-3,-1,1,3,5,-4,-2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 133: ordered column 90, short triple 0, long set 47. -/
theorem accept133 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 133) (B 133)).det = 0 := by
  have hr : A 133 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 133 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel133 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel133 0) = 3 := by decide
    rw [hw]
    decide

private def kernel134 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,4,-5,8,-1,1,-8,5,-4,-2],
     ![0,3,-5,-2,1,4,-4,-1,2,5,-3],
     ![0,-3,5,2,-1,-4,4,1,-2,-5,3],
     ![0,-2,-4,5,-8,1,-1,8,-5,4,2],
     ![0,-8,-5,9,1,4,-4,-1,-9,5,8],
     ![0,-7,-3,1,5,-2,2,-5,-1,3,7],
     ![0,7,3,-1,-5,2,-2,5,1,-3,-7],
     ![0,8,5,-9,-1,-4,4,1,9,-5,-8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 134: ordered column 90, short triple 0, long set 60. -/
theorem accept134 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 134) (B 134)).det = 0 := by
  have hr : A 134 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 134 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel134 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel134 0) = 63 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
