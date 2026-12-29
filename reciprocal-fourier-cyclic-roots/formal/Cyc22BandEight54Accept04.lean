module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel020 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,15,-16,-3,-1,12,3,-6,-4,-2],
     ![0,-12,-2,8,-4,6,-6,4,-8,2,12],
     ![0,12,2,-8,4,-6,6,-4,8,-2,-12],
     ![0,-2,-4,-6,3,12,-1,-3,-16,15,2],
     ![0,4,-3,-10,5,9,2,-5,-12,14,-4],
     ![0,-12,-2,8,-4,6,-6,4,-8,2,12],
     ![0,12,2,-8,4,-6,6,-4,8,-2,-12],
     ![0,-4,14,-12,-5,2,9,5,-10,-3,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 20: ordered column 65, short triple 0, long set 269. -/
theorem accept020 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 20) (B 20)).det = 0 := by
  have hr : A 20 = ![1,3,4,5,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 20 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel020 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel020 0) = 23 := by decide
    rw [hw]
    decide

private def kernel021 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![11,-4,-19,10,17,-20,-2,16,12,-25,4],
     ![0,-20,4,28,-14,-12,12,14,-28,-4,20],
     ![0,20,-4,-28,14,12,-12,-14,28,4,-20],
     ![11,4,-25,12,16,-2,-20,17,10,-19,-4],
     ![11,14,-27,-2,23,4,-26,10,24,-17,-14],
     ![0,-20,4,28,-14,-12,12,14,-28,-4,20],
     ![0,20,-4,-28,14,12,-12,-14,28,4,-20],
     ![11,-14,-17,24,10,-26,4,23,-2,-27,14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 21: ordered column 65, short triple 0, long set 402. -/
theorem accept021 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 21) (B 21)).det = 0 := by
  have hr : A 21 = ![2,6,7,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 21 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel021 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel021 0) = 46 := by decide
    rw [hw]
    decide

private def kernel022 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-14,16,2,-1,18,-18,1,-2,-16,14],
     ![0,-15,14,-1,-16,2,-2,16,1,-14,15],
     ![0,15,-14,1,16,-2,2,-16,-1,14,-15],
     ![0,14,-16,-2,1,-18,18,-1,2,16,-14],
     ![0,-1,-13,-3,18,-5,5,-18,3,13,1],
     ![0,-13,-15,16,14,1,-1,-14,-16,15,13],
     ![0,13,15,-16,-14,-1,1,14,16,-15,-13],
     ![0,1,13,3,-18,5,-5,18,-3,-13,-1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 22: ordered column 67, short triple 0, long set 27. -/
theorem accept022 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 22) (B 22)).det = 0 := by
  have hr : A 22 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 22 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel022 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel022 0) = 18 := by decide
    rw [hw]
    decide

private def kernel023 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,-9,3,4,5,-5,-4,-3,9,10],
     ![0,5,10,4,-13,-8,8,13,-4,-10,-5],
     ![0,-5,-10,-4,13,8,-8,-13,4,10,5],
     ![0,10,9,-3,-4,-5,5,4,3,-9,-10],
     ![0,4,-3,-10,-6,-2,2,6,10,3,-4],
     ![0,8,16,13,-1,-4,4,1,-13,-16,-8],
     ![0,-8,-16,-13,1,4,-4,-1,13,16,8],
     ![0,-4,3,10,6,2,-2,-6,-10,-3,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 23: ordered column 67, short triple 0, long set 47. -/
theorem accept023 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 23) (B 23)).det = 0 := by
  have hr : A 23 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 23 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel023 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel023 0) = 63 := by decide
    rw [hw]
    decide

private def kernel024 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-7,8,-10,5,-2,2,-5,10,-8,7],
     ![0,-2,7,-6,3,1,-1,-3,6,-7,2],
     ![0,2,-7,6,-3,-1,1,3,-6,7,-2],
     ![0,7,-8,10,-5,2,-2,5,-10,8,-7],
     ![0,-6,-1,15,-13,3,-3,13,-15,1,6],
     ![0,10,-2,-14,7,6,-6,-7,14,2,-10],
     ![0,-10,2,14,-7,-6,6,7,-14,-2,10],
     ![0,6,1,-15,13,-3,3,-13,15,-1,-6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 24: ordered column 67, short triple 0, long set 60. -/
theorem accept024 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 24) (B 24)).det = 0 := by
  have hr : A 24 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 24 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel024 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel024 0) = 17 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
