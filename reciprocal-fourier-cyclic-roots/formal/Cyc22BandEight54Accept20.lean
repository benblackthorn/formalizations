module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel100 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-32,13,-19,-7,27,-27,7,19,-13,32],
     ![0,-4,14,-12,-16,2,-2,16,12,-14,4],
     ![0,4,-14,12,16,-2,2,-16,-12,14,-4],
     ![0,32,-13,19,7,-27,27,-7,-19,13,-32],
     ![0,-10,-9,3,15,5,-5,-15,-3,9,10],
     ![0,16,-34,4,-2,-30,30,2,-4,34,-16],
     ![0,-16,34,-4,2,30,-30,-2,4,-34,16],
     ![0,10,9,-3,-15,-5,5,15,3,-9,-10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 100: ordered column 83, short triple 0, long set 156. -/
theorem accept100 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 100) (B 100)).det = 0 := by
  have hr : A 100 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 100 = ![1,3,8,10,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel100 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel100 0) = 4 := by decide
    rw [hw]
    decide

private def kernel101 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,14,-16,9,1,-18,18,-1,-9,16,-14],
     ![0,-12,-2,-14,18,28,-28,-18,14,2,12],
     ![0,12,2,14,-18,-28,28,18,-14,-2,-12],
     ![0,-14,16,-9,-1,18,-18,1,9,-16,14],
     ![0,-30,6,9,1,4,-4,-1,-9,-6,30],
     ![0,4,30,-10,-28,-2,2,28,10,-30,-4],
     ![0,-4,-30,10,28,2,-2,-28,-10,30,4],
     ![0,30,-6,-9,-1,-4,4,1,9,6,-30]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 101: ordered column 83, short triple 0, long set 175. -/
theorem accept101 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 101) (B 101)).det = 0 := by
  have hr : A 101 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 101 = ![1,3,8,10,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel101 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel101 0) = 21 := by decide
    rw [hw]
    decide

private def kernel102 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,21,9,8,7,17,-17,-7,-8,-9,-21],
     ![0,15,-3,-21,-6,-2,2,6,21,3,-15],
     ![0,-15,3,21,6,2,-2,-6,-21,-3,15],
     ![0,-21,-9,-8,-7,-17,17,7,8,9,21],
     ![0,-20,-7,-5,-3,-1,1,3,5,7,20],
     ![0,16,-12,4,20,3,-3,-20,-4,12,-16],
     ![0,-16,12,-4,-20,-3,3,20,4,-12,16],
     ![0,20,7,5,3,1,-1,-3,-5,-7,-20]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 102: ordered column 84, short triple 0, long set 27. -/
theorem accept102 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 102) (B 102)).det = 0 := by
  have hr : A 102 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 102 = ![1,3,8,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel102 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel102 0) = 32 := by decide
    rw [hw]
    decide

private def kernel103 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-7,-3,1,-17,9,-9,17,-1,3,7],
     ![0,6,1,7,2,-14,14,-2,-7,-1,-6],
     ![0,-6,-1,-7,-2,14,-14,2,7,1,6],
     ![0,7,3,-1,17,-9,9,-17,1,-3,-7],
     ![0,14,17,9,12,-7,7,-12,-9,-17,-14],
     ![0,-9,4,-16,-14,-1,1,14,16,-4,9],
     ![0,9,-4,16,14,1,-1,-14,-16,4,-9],
     ![0,-14,-17,-9,-12,7,-7,12,9,17,14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 103: ordered column 84, short triple 0, long set 47. -/
theorem accept103 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 103) (B 103)).det = 0 := by
  have hr : A 103 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 103 = ![1,3,8,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel103 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel103 0) = 24 := by decide
    rw [hw]
    decide

private def kernel104 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,10,4,-13,14,-14,13,-4,-10,6],
     ![0,13,-7,6,-3,-23,23,3,-6,7,-13],
     ![0,-13,7,-6,3,23,-23,-3,6,-7,13],
     ![0,6,-10,-4,13,-14,14,-13,4,10,-6],
     ![0,-10,13,-8,4,-17,17,-4,8,-13,10],
     ![0,19,-6,-9,10,-4,4,-10,9,6,-19],
     ![0,-19,6,9,-10,4,-4,10,-9,-6,19],
     ![0,10,-13,8,-4,17,-17,4,-8,13,-10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 104: ordered column 84, short triple 0, long set 60. -/
theorem accept104 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 104) (B 104)).det = 0 := by
  have hr : A 104 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 104 = ![1,3,8,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel104 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel104 0) = 2 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
