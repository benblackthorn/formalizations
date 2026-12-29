module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel095 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,-13,-3,-4,-5,5,4,3,13,-10],
     ![0,4,19,-10,-6,9,-9,6,10,-19,-4],
     ![0,-4,-19,10,6,-9,9,-6,-10,19,4],
     ![0,-10,13,3,4,5,-5,-4,-3,-13,10],
     ![0,10,20,-14,-15,-5,5,15,14,-20,-10],
     ![0,-16,-10,-4,24,19,-19,-24,4,10,16],
     ![0,16,10,4,-24,-19,19,24,-4,-10,-16],
     ![0,-10,-20,14,15,5,-5,-15,-14,20,10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 95: ordered column 83, short triple 0, long set 67. -/
theorem accept095 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 95) (B 95)).det = 0 := by
  have hr : A 95 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 95 = ![1,3,8,10,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel095 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel095 0) = 23 := by decide
    rw [hw]
    decide

private def kernel096 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-15,25,-12,17,2,-2,-17,12,-25,15],
     ![0,-28,10,4,-24,14,-14,24,-4,-10,28],
     ![0,28,-10,-4,24,-14,14,-24,4,10,-28],
     ![0,15,-25,12,-17,-2,2,17,-12,25,-15],
     ![0,7,-19,-12,-5,2,-2,5,12,19,-7],
     ![0,2,-18,28,8,-34,34,-8,-28,18,-2],
     ![0,-2,18,-28,-8,34,-34,8,28,-18,2],
     ![0,-7,19,12,5,-2,2,-5,-12,-19,7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 96: ordered column 83, short triple 0, long set 102. -/
theorem accept096 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 96) (B 96)).det = 0 := by
  have hr : A 96 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 96 = ![1,3,8,10,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel096 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel096 0) = 57 := by decide
    rw [hw]
    decide

private def kernel097 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,19,5,24,-23,-15,15,23,-24,-5,-19],
     ![0,12,2,-30,-18,16,-16,18,30,-2,-12],
     ![0,-12,-2,30,18,-16,16,-18,-30,2,12],
     ![0,-19,-5,-24,23,15,-15,-23,24,5,19],
     ![0,-47,27,2,-23,7,-7,23,-2,-27,47],
     ![0,-4,36,-34,-16,2,-2,16,34,-36,4],
     ![0,4,-36,34,16,-2,2,-16,-34,36,-4],
     ![0,47,-27,-2,23,-7,7,-23,2,27,-47]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 97: ordered column 83, short triple 0, long set 115. -/
theorem accept097 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 97) (B 97)).det = 0 := by
  have hr : A 97 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 97 = ![1,3,8,10,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel097 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel097 0) = 39 := by decide
    rw [hw]
    decide

private def kernel098 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,9,8,-15,-16,16,15,-8,-9,-10],
     ![0,-18,-36,12,16,-2,2,-16,-12,36,18],
     ![0,18,36,-12,-16,2,-2,16,12,-36,-18],
     ![0,-10,-9,-8,15,16,-16,-15,8,9,10],
     ![0,10,9,8,-15,-16,16,15,-8,-9,-10],
     ![0,-16,12,-4,-20,-14,14,20,4,-12,16],
     ![0,16,-12,4,20,14,-14,-20,-4,12,-16],
     ![0,-10,-9,-8,15,16,-16,-15,8,9,10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 98: ordered column 83, short triple 0, long set 122. -/
theorem accept098 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 98) (B 98)).det = 0 := by
  have hr : A 98 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 98 = ![1,3,8,10,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel098 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel098 0) = 62 := by decide
    rw [hw]
    decide

private def kernel099 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,5,-45,15,9,3,-3,-9,-15,45,-5],
     ![0,-20,4,-16,8,10,-10,-8,16,-4,20],
     ![0,20,-4,16,-8,-10,10,8,-16,4,-20],
     ![0,-5,45,-15,-9,-3,3,9,15,-45,5],
     ![0,5,-1,-7,9,-19,19,-9,7,1,-5],
     ![0,-30,-16,-2,12,4,-4,-12,2,16,30],
     ![0,30,16,2,-12,-4,4,12,-2,-16,-30],
     ![0,-5,1,7,-9,19,-19,9,-7,-1,5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 99: ordered column 83, short triple 0, long set 149. -/
theorem accept099 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 99) (B 99)).det = 0 := by
  have hr : A 99 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 99 = ![1,3,8,10,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel099 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel099 0) = 64 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
