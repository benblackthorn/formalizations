module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel110 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,3,6,-2,-10,4,-4,10,2,-6,-3],
     ![0,10,-2,8,18,6,-6,-18,-8,2,-10],
     ![0,-10,2,-8,-18,-6,6,18,8,-2,10],
     ![0,-3,-6,2,10,-4,4,-10,-2,6,3],
     ![0,5,10,4,-2,-8,8,2,-4,-10,-5],
     ![0,-4,14,10,6,2,-2,-6,-10,-14,4],
     ![0,4,-14,-10,-6,-2,2,6,10,14,-4],
     ![0,-5,-10,-4,2,8,-8,-2,4,10,5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 110: ordered column 84, short triple 0, long set 156. -/
theorem accept110 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 110) (B 110)).det = 0 := by
  have hr : A 110 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 110 = ![1,3,8,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel110 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel110 0) = 2 := by decide
    rw [hw]
    decide

private def kernel111 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,29,14,-12,-38,-20,20,38,12,-14,-29],
     ![0,16,10,4,-2,-8,8,2,-4,-10,-16],
     ![0,-16,-10,-4,2,8,-8,-2,4,10,16],
     ![0,-29,-14,12,38,20,-20,-38,-12,14,29],
     ![0,-3,-6,2,10,-4,4,-10,-2,6,3],
     ![0,-24,-26,16,36,12,-12,-36,-16,26,24],
     ![0,24,26,-16,-36,-12,12,36,16,-26,-24],
     ![0,3,6,-2,-10,4,-4,10,2,-6,-3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 111: ordered column 84, short triple 0, long set 175. -/
theorem accept111 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 111) (B 111)).det = 0 := by
  have hr : A 111 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 111 = ![1,3,8,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel111 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel111 0) = 19 := by decide
    rw [hw]
    decide

private def kernel112 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,-2,-3,7,-5,5,-7,3,2,-10],
     ![0,4,8,-10,-6,9,-9,6,10,-8,-4],
     ![0,-4,-8,10,6,-9,9,-6,-10,8,4],
     ![0,-10,2,3,-7,5,-5,7,-3,-2,10],
     ![0,4,8,-10,-6,9,-9,6,10,-8,-4],
     ![0,-3,16,2,-12,-4,4,12,-2,-16,3],
     ![0,3,-16,-2,12,4,-4,-12,2,16,-3],
     ![0,-4,-8,10,6,-9,9,-6,-10,8,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 112: ordered column 86, short triple 0, long set 27. -/
theorem accept112 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 112) (B 112)).det = 0 := by
  have hr : A 112 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 112 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel112 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel112 0) = 21 := by decide
    rw [hw]
    decide

private def kernel113 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,8,-10,5,-13,13,-5,10,-8,-4],
     ![0,17,12,-4,-20,-3,3,20,4,-12,-17],
     ![0,-17,-12,4,20,3,-3,-20,-4,12,17],
     ![0,-4,-8,10,-5,13,-13,5,-10,8,4],
     ![0,-5,-10,7,2,8,-8,-2,-7,10,5],
     ![0,-10,-9,3,15,5,-5,-15,-3,9,10],
     ![0,10,9,-3,-15,-5,5,15,3,-9,-10],
     ![0,5,10,-7,-2,-8,8,2,7,-10,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 113: ordered column 86, short triple 0, long set 47. -/
theorem accept113 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 113) (B 113)).det = 0 := by
  have hr : A 113 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 113 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel113 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel113 0) = 11 := by decide
    rw [hw]
    decide

private def kernel114 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-17,10,-18,-2,3,-3,2,18,-10,17],
     ![0,13,-18,17,8,-12,12,-8,-17,18,-13],
     ![0,-13,18,-17,-8,12,-12,8,17,-18,13],
     ![0,17,-10,18,2,-3,3,-2,-18,10,-17],
     ![0,2,4,-5,-3,21,-21,3,5,-4,-2],
     ![0,-18,8,1,-6,-2,2,6,-1,-8,18],
     ![0,18,-8,-1,6,2,-2,-6,1,8,-18],
     ![0,-2,-4,5,3,-21,21,-3,-5,4,2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 114: ordered column 86, short triple 0, long set 60. -/
theorem accept114 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 114) (B 114)).det = 0 := by
  have hr : A 114 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 114 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel114 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel114 0) = 24 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
