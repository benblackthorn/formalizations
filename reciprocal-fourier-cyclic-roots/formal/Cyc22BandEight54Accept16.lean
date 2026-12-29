module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel080 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-14,1,16,-24,24,-16,-1,14,-4],
     ![0,-24,40,-28,3,12,-12,-3,28,-40,24],
     ![0,24,-40,28,-3,-12,12,3,-28,40,-24],
     ![0,-4,14,-1,-16,24,-24,16,1,-14,4],
     ![0,19,-28,13,10,-26,26,-10,-13,28,-19],
     ![0,-18,30,-10,-17,31,-31,17,10,-30,18],
     ![0,18,-30,10,17,-31,31,-17,-10,30,-18],
     ![0,-19,28,-13,-10,26,-26,10,13,-28,19]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 80: ordered column 75, short triple 0, long set 156. -/
theorem accept080 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 80) (B 80)).det = 0 := by
  have hr : A 80 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 80 = ![1,2,9,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel080 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel080 0) = 36 := by decide
    rw [hw]
    decide

private def kernel081 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,2,3,-29,38,-38,29,-3,-2,10],
     ![0,16,-67,-18,9,-74,74,-9,18,67,-16],
     ![0,-16,67,18,-9,74,-74,9,-18,-67,16],
     ![0,10,-2,-3,29,-38,38,-29,3,2,-10],
     ![0,-31,-18,-27,-58,43,-43,58,27,18,31],
     ![0,45,-42,36,26,-50,50,-26,-36,42,-45],
     ![0,-45,42,-36,-26,50,-50,26,36,-42,45],
     ![0,31,18,27,58,-43,43,-58,-27,-18,-31]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 81: ordered column 75, short triple 0, long set 175. -/
theorem accept081 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 81) (B 81)).det = 0 := by
  have hr : A 81 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 81 = ![1,2,9,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel081 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel081 0) = 52 := by decide
    rw [hw]
    decide

private def kernel082 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,20,-3,-15,-5,5,15,3,-20,1],
     ![0,-38,1,18,2,-3,3,-2,-18,-1,38],
     ![0,38,-1,-18,-2,3,-3,2,18,1,-38],
     ![0,1,-20,3,15,5,-5,-15,-3,20,-1],
     ![0,1,-20,3,15,5,-5,-15,-3,20,-1],
     ![0,19,16,2,-23,-15,15,23,-2,-16,-19],
     ![0,-19,-16,-2,23,15,-15,-23,2,16,19],
     ![0,-1,20,-3,-15,-5,5,15,3,-20,1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 82: ordered column 76, short triple 0, long set 27. -/
theorem accept082 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 82) (B 82)).det = 0 := by
  have hr : A 82 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 82 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel082 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel082 0) = 53 := by decide
    rw [hw]
    decide

private def kernel083 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-3,1,5,-2,2,-5,-1,3,-4],
     ![0,9,-4,-6,3,1,-1,-3,6,4,-9],
     ![0,-9,4,6,-3,-1,1,3,-6,-4,9],
     ![0,-4,3,-1,-5,2,-2,5,1,-3,4],
     ![0,7,3,-12,6,13,-13,-6,12,-3,-7],
     ![0,-10,2,3,-7,-6,6,7,-3,-2,10],
     ![0,10,-2,-3,7,6,-6,-7,3,2,-10],
     ![0,-7,-3,12,-6,-13,13,6,-12,3,7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 83: ordered column 76, short triple 0, long set 47. -/
theorem accept083 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 83) (B 83)).det = 0 := by
  have hr : A 83 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 83 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel083 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel083 0) = 33 := by decide
    rw [hw]
    decide

private def kernel084 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,5,-1,4,9,-8,8,-9,-4,1,-5],
     ![0,3,-5,-2,1,-7,7,-1,2,5,-3],
     ![0,-3,5,2,-1,7,-7,1,-2,-5,3],
     ![0,-5,1,-4,-9,8,-8,9,4,-1,5],
     ![0,-5,1,-4,2,-3,3,-2,4,-1,5],
     ![0,4,8,1,5,-2,2,-5,-1,-8,-4],
     ![0,-4,-8,-1,-5,2,-2,5,1,8,4],
     ![0,5,-1,4,-2,3,-3,2,-4,1,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 84: ordered column 76, short triple 0, long set 60. -/
theorem accept084 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 84) (B 84)).det = 0 := by
  have hr : A 84 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 84 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel084 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel084 0) = 47 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
