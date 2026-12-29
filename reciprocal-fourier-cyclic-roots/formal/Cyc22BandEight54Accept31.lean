module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel155 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,15,8,12,16,-2,2,-16,-12,-8,-15],
     ![0,-5,1,-15,-9,8,-8,9,15,-1,5],
     ![0,5,-1,15,9,-8,8,-9,-15,1,-5],
     ![0,-15,-8,-12,-16,2,-2,16,12,8,15],
     ![0,-12,9,-3,7,-5,5,-7,3,-9,12],
     ![0,-2,-4,5,3,-21,21,-3,-5,4,2],
     ![0,2,4,-5,-3,21,-21,3,5,-4,-2],
     ![0,12,-9,3,-7,5,-5,7,-3,9,-12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 155: ordered column 93, short triple 0, long set 67. -/
theorem accept155 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 155) (B 155)).det = 0 := by
  have hr : A 155 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 155 = ![1,3,8,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel155 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel155 0) = 4 := by decide
    rw [hw]
    decide

private def kernel156 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,32,26,-2,-8,8,2,-26,-32,6],
     ![0,2,4,28,-3,-1,1,3,-28,-4,-2],
     ![0,-2,-4,-28,3,1,-1,-3,28,4,2],
     ![0,6,-32,-26,2,8,-8,-2,26,32,-6],
     ![0,-4,14,10,17,13,-13,-17,-10,-14,4],
     ![0,-8,6,20,12,-18,18,-12,-20,-6,8],
     ![0,8,-6,-20,-12,18,-18,12,20,6,-8],
     ![0,4,-14,-10,-17,-13,13,17,10,14,-4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 156: ordered column 93, short triple 0, long set 102. -/
theorem accept156 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 156) (B 156)).det = 0 := by
  have hr : A 156 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 156 = ![1,3,8,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel156 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel156 0) = 21 := by decide
    rw [hw]
    decide

private def kernel157 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,24,14,4,-28,28,-4,-14,-24,10],
     ![0,-15,-30,21,-16,24,-24,16,-21,30,15],
     ![0,15,30,-21,16,-24,24,-16,21,-30,-15],
     ![0,10,-24,-14,-4,28,-28,4,14,24,-10],
     ![0,19,-6,-31,-12,-4,4,12,31,6,-19],
     ![0,-6,10,4,42,-8,8,-42,-4,-10,6],
     ![0,6,-10,-4,-42,8,-8,42,4,10,-6],
     ![0,-19,6,31,12,4,-4,-12,-31,-6,19]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 157: ordered column 93, short triple 0, long set 115. -/
theorem accept157 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 157) (B 157)).det = 0 := by
  have hr : A 157 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 157 = ![1,3,8,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel157 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel157 0) = 19 := by decide
    rw [hw]
    decide

private def kernel158 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-18,-14,-32,-28,20,-20,28,32,14,18],
     ![0,-5,-10,-4,-9,8,-8,9,4,10,5],
     ![0,5,10,4,9,-8,8,-9,-4,-10,-5],
     ![0,18,14,32,28,-20,20,-28,-32,-14,-18],
     ![0,-23,20,-14,-15,6,-6,15,14,-20,23],
     ![0,-24,-4,-28,-8,-10,10,8,28,4,24],
     ![0,24,4,28,8,10,-10,-8,-28,-4,-24],
     ![0,23,-20,14,15,-6,6,-15,-14,20,-23]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 158: ordered column 93, short triple 0, long set 122. -/
theorem accept158 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 158) (B 158)).det = 0 := by
  have hr : A 158 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 158 = ![1,3,8,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel158 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel158 0) = 49 := by decide
    rw [hw]
    decide

private def kernel159 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,4,28,8,-12,12,-8,-28,-4,-2],
     ![0,-19,-16,-24,1,15,-15,-1,24,16,19],
     ![0,19,16,24,-1,-15,15,1,-24,-16,-19],
     ![0,-2,-4,-28,-8,12,-12,8,28,4,2],
     ![0,27,10,4,9,3,-3,-9,-4,-10,-27],
     ![0,-34,-24,-14,-26,-16,16,26,14,24,34],
     ![0,34,24,14,26,16,-16,-26,-14,-24,-34],
     ![0,-27,-10,-4,-9,-3,3,9,4,10,27]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 159: ordered column 93, short triple 0, long set 149. -/
theorem accept159 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 159) (B 159)).det = 0 := by
  have hr : A 159 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 159 = ![1,3,8,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel159 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel159 0) = 39 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
