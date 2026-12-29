module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel010 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,5,24,10,7,-7,-10,-24,-5,3],
     ![0,-15,3,10,-27,-20,20,27,-10,-3,15],
     ![0,15,-3,-10,27,20,-20,-27,10,3,-15],
     ![0,3,-5,-24,-10,-7,7,10,24,5,-3],
     ![0,5,10,-7,-13,-19,19,13,7,-10,-5],
     ![0,18,14,-12,-5,2,-2,5,12,-14,-18],
     ![0,-18,-14,12,5,-2,2,-5,-12,14,18],
     ![0,-5,-10,7,13,19,-19,-13,-7,10,5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 10: ordered column 65, short triple 0, long set 27. -/
theorem accept010 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 10) (B 10)).det = 0 := by
  have hr : A 10 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 10 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel010 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel010 0) = 40 := by decide
    rw [hw]
    decide

private def kernel011 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,12,-9,14,-7,16,-16,7,-14,9,-12],
     ![0,16,-12,-7,-2,14,-14,2,7,12,-16],
     ![0,-16,12,7,2,-14,14,-2,-7,-12,16],
     ![0,-12,9,-14,7,-16,16,-7,14,-9,12],
     ![0,-9,-7,-5,-3,-12,12,3,5,7,9],
     ![0,5,10,-7,9,14,-14,-9,7,-10,-5],
     ![0,-5,-10,7,-9,-14,14,9,-7,10,5],
     ![0,9,7,5,3,12,-12,-3,-5,-7,-9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 11: ordered column 65, short triple 0, long set 47. -/
theorem accept011 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 11) (B 11)).det = 0 := by
  have hr : A 11 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 11 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel011 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel011 0) = 3 := by decide
    rw [hw]
    decide

private def kernel012 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-3,1,5,-2,2,-5,-1,3,-4],
     ![0,9,-4,-6,3,1,-1,-3,6,4,-9],
     ![0,-9,4,6,-3,-1,1,3,-6,-4,9],
     ![0,-4,3,-1,-5,2,-2,5,1,-3,4],
     ![0,8,-6,-9,-1,7,-7,1,9,6,-8],
     ![0,-13,7,16,-8,-10,10,8,-16,-7,13],
     ![0,13,-7,-16,8,10,-10,-8,16,7,-13],
     ![0,-8,6,9,1,-7,7,-1,-9,-6,8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 12: ordered column 65, short triple 0, long set 60. -/
theorem accept012 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 12) (B 12)).det = 0 := by
  have hr : A 12 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 12 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel012 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel012 0) = 33 := by decide
    rw [hw]
    decide

private def kernel013 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-7,-14,-10,-6,-2,2,6,10,14,7],
     ![0,9,7,5,3,1,-1,-3,-5,-7,-9],
     ![0,-9,-7,-5,-3,-1,1,3,5,7,9],
     ![0,7,14,10,6,2,-2,-6,-10,-14,-7],
     ![0,8,5,2,10,7,-7,-10,-2,-5,-8],
     ![0,-13,-4,5,-8,-10,10,8,-5,4,13],
     ![0,13,4,-5,8,10,-10,-8,5,-4,-13],
     ![0,-8,-5,-2,-10,-7,7,10,2,5,8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 13: ordered column 65, short triple 0, long set 67. -/
theorem accept013 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 13) (B 13)).det = 0 := by
  have hr : A 13 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 13 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel013 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel013 0) = 62 := by decide
    rw [hw]
    decide

private def kernel014 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,21,-29,20,-52,52,-20,29,-21,6],
     ![0,36,28,-2,-10,-18,18,10,2,-28,-36],
     ![0,-36,-28,2,10,18,-18,-10,-2,28,36],
     ![0,6,-21,29,-20,52,-52,20,-29,21,-6],
     ![0,32,9,19,-48,6,-6,48,-19,-9,-32],
     ![0,-8,6,20,-10,26,-26,10,-20,-6,8],
     ![0,8,-6,-20,10,-26,26,-10,20,6,-8],
     ![0,-32,-9,-19,48,-6,6,-48,19,9,32]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 14: ordered column 65, short triple 0, long set 102. -/
theorem accept014 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 14) (B 14)).det = 0 := by
  have hr : A 14 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 14 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel014 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel014 0) = 57 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
