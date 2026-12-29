module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel120 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,-10,-4,13,8,-8,-13,4,10,-6],
     ![0,20,-4,-6,-8,-10,10,8,6,4,-20],
     ![0,-20,4,6,8,10,-10,-8,-6,-4,20],
     ![0,-6,10,4,-13,-8,8,13,-4,-10,6],
     ![0,-24,-4,-6,3,12,-12,-3,6,4,24],
     ![0,-4,14,-12,6,24,-24,-6,12,-14,4],
     ![0,4,-14,12,-6,-24,24,6,-12,14,-4],
     ![0,24,4,6,-3,-12,12,3,-6,-4,-24]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 120: ordered column 86, short triple 0, long set 156. -/
theorem accept120 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 120) (B 120)).det = 0 := by
  have hr : A 120 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 120 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel120 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel120 0) = 12 := by decide
    rw [hw]
    decide

private def kernel121 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,7,36,65,61,24,-24,-61,-65,-36,-7],
     ![0,-6,-34,-40,-24,-8,8,24,40,34,6],
     ![0,6,34,40,24,8,-8,-24,-40,-34,-6],
     ![0,-7,-36,-65,-61,-24,24,61,65,36,7],
     ![0,-17,-12,-7,-13,-8,8,13,7,12,17],
     ![0,32,42,8,-26,-16,16,26,-8,-42,-32],
     ![0,-32,-42,-8,26,16,-16,-26,8,42,32],
     ![0,17,12,7,13,8,-8,-13,-7,-12,-17]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 121: ordered column 86, short triple 0, long set 175. -/
theorem accept121 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 121) (B 121)).det = 0 := by
  have hr : A 121 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 121 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel121 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel121 0) = 65 := by decide
    rw [hw]
    decide

private def kernel122 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,20,-4,16,3,12,-12,-3,-16,4,-20],
     ![0,-3,5,-20,-1,7,-7,1,20,-5,3],
     ![0,3,-5,20,1,-7,7,-1,-20,5,-3],
     ![0,-20,4,-16,-3,-12,12,3,16,-4,20],
     ![0,6,-21,-15,2,-3,3,-2,15,21,-6],
     ![0,7,-8,21,17,-9,9,-17,-21,8,-7],
     ![0,-7,8,-21,-17,9,-9,17,21,-8,7],
     ![0,-6,21,15,-2,3,-3,2,-15,-21,6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 122: ordered column 89, short triple 0, long set 27. -/
theorem accept122 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 122) (B 122)).det = 0 := by
  have hr : A 122 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 122 = ![1,3,8,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel122 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel122 0) = 26 := by decide
    rw [hw]
    decide

private def kernel123 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-14,16,-9,-1,-4,4,1,9,-16,14],
     ![0,12,-9,14,-7,-17,17,7,-14,9,-12],
     ![0,-12,9,-14,7,17,-17,-7,14,-9,12],
     ![0,14,-16,9,1,4,-4,-1,-9,16,-14],
     ![0,-2,7,-6,14,1,-1,-14,6,-7,2],
     ![0,-17,-1,-7,9,3,-3,-9,7,1,17],
     ![0,17,1,7,-9,-3,3,9,-7,-1,-17],
     ![0,2,-7,6,-14,-1,1,14,-6,7,-2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 123: ordered column 89, short triple 0, long set 47. -/
theorem accept123 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 123) (B 123)).det = 0 := by
  have hr : A 123 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 123 = ![1,3,8,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel123 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel123 0) = 32 := by decide
    rw [hw]
    decide

private def kernel124 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,9,19,-4,6,-6,4,-19,-9,-10],
     ![0,4,8,-10,-17,-13,13,17,10,-8,-4],
     ![0,-4,-8,10,17,13,-13,-17,-10,8,4],
     ![0,-10,-9,-19,4,-6,6,-4,19,9,10],
     ![0,3,6,-13,23,-7,7,-23,13,-6,-3],
     ![0,-13,-4,-6,14,-10,10,-14,6,4,13],
     ![0,13,4,6,-14,10,-10,14,-6,-4,-13],
     ![0,-3,-6,13,-23,7,-7,23,-13,6,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 124: ordered column 89, short triple 0, long set 60. -/
theorem accept124 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 124) (B 124)).det = 0 := by
  have hr : A 124 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 124 = ![1,3,8,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel124 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel124 0) = 22 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
