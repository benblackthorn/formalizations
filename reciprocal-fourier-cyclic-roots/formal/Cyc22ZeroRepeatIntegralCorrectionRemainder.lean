module

public import Cyc22ZeroRepeatActualFourCofactor
public import Cyc22ZeroRepeatShiftedCorrection

set_option autoImplicit false

public section

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

/-- Add the indicator corrections only in the two tagged minority columns. -/
@[expose] def addMinorityCorrections {R K : Type*} [CommRing R] [DecidableEq K]
    (M : Matrix (Fin 5) (Fin 5) R) (z : Fin 5 → K) (y0 y1 : K) (g : R) :
    Matrix (Fin 5) (Fin 5) R :=
  fun i j => M i j + (if j = 3 then (if z i = y0 then g else 0)
                      else if j = 4 then (if z i = y1 then g else 0) else 0)

theorem det_add_minority_corrections {R K : Type*} [CommRing R] [DecidableEq K]
    (M : Matrix (Fin 5) (Fin 5) R) (z : Fin 5 → K) (y0 y1 : K) (g : R) :
    (addMinorityCorrections M z y0 y1 g).det =
      M.det + (oneCorrectionColumn M z y0 3 g).det +
        (oneCorrectionColumn M z y1 4 g).det + (twoCorrectionColumns M z y0 y1 g).det := by
  let u0 : Fin 5 → R := fun i => M i 3
  let u1 : Fin 5 → R := fun i => M i 4
  let e0 : Fin 5 → R := fun i => if z i = y0 then g else 0
  let e1 : Fin 5 → R := fun i => if z i = y1 then g else 0
  have h (a b : Fin 5 → R) (i j : Fin 5) :
      ((M.updateCol 3 a).updateCol 4 b) i j =
        if j = 3 then a i else if j = 4 then b i else M i j := by
    fin_cases j <;> simp [Matrix.updateCol]
  have both : addMinorityCorrections M z y0 y1 g =
      (M.updateCol 3 (u0+e0)).updateCol 4 (u1+e1) := by
    ext i j
    rw [h]
    fin_cases j <;> simp [addMinorityCorrections,u0,u1,e0,e1]
  have main : (M.updateCol 3 u0).updateCol 4 u1 = M := by
    ext i j
    rw [h]
    fin_cases j <;> simp [u0,u1]
  have one0 : (M.updateCol 3 e0).updateCol 4 u1 = oneCorrectionColumn M z y0 3 g := by
    ext i j
    rw [h]
    fin_cases j <;> simp [oneCorrectionColumn,e0,u1]
  have one1 : (M.updateCol 3 u0).updateCol 4 e1 = oneCorrectionColumn M z y1 4 g := by
    ext i j
    rw [h]
    fin_cases j <;> simp [oneCorrectionColumn,e1,u0]
  have two : (M.updateCol 3 e0).updateCol 4 e1 = twoCorrectionColumns M z y0 y1 g := by
    ext i j
    rw [h]
    fin_cases j <;> simp [twoCorrectionColumns,e0,e1]
  have expand (v : Fin 5 → R) :
      ((M.updateCol 3 (u0+e0)).updateCol 4 v).det =
        ((M.updateCol 3 u0).updateCol 4 v).det + ((M.updateCol 3 e0).updateCol 4 v).det := by
    have commute (a : Fin 5 → R) :
        (M.updateCol 3 a).updateCol 4 v = (M.updateCol 4 v).updateCol 3 a := by
      ext i j
      rw [h]
      fin_cases j <;> simp [Matrix.updateCol]
    rw [commute,Matrix.det_updateCol_add,← commute,← commute]
  rw [both,Matrix.det_updateCol_add,expand,expand,main,one0,one1,two,← add_assoc]

/-- Canonical integral denominator-cleared original matrix. A column tag is
never inferred from its residue: H and Y may have the same residue. -/
@[expose] noncomputable def integralCorrectedFive
    (z : Fin 5 → Fin 11) (H : Fin 3 → Fin 11) (N : Finset (Fin 11)) (y0 y1 : Fin 11) :
    Matrix (Fin 5) (Fin 5) ℤ[X] :=
  addMinorityCorrections (actualFiveMainColumns X z H N y0 y1)
    z y0 y1 (X^100 * elevenCorrection)

/-- Exact same ordered entries under polynomial composition. -/
theorem integralCorrectedFive_map (S : ℤ[X])
    (z : Fin 5 → Fin 11) (H : Fin 3 → Fin 11) (N : Finset (Fin 11)) (y0 y1 : Fin 11) :
    (integralCorrectedFive z H N y0 y1).map (Polynomial.compRingHom S) =
      addMinorityCorrections (actualFiveMainColumns S z H N y0 y1)
        z y0 y1 (shiftedCorrection S 100) := by
  have hc : Polynomial.compRingHom S (X^100 * elevenCorrection) =
      shiftedCorrection S 100 := integral_correction_comp S 100
  have hx : Polynomial.compRingHom S (X : ℤ[X]) = S := Polynomial.X_comp
  funext i j
  simp only [integralCorrectedFive,Matrix.map_apply,addMinorityCorrections,map_add]
  congr 1
  · refine Fin.lastCases ?_ (fun t : Fin 4 => ?_) j
    · simp only [actualFiveMainColumns,Fin.lastCases_last,map_sum,map_mul,map_ofNat,map_pow,hx]
    · refine Fin.lastCases ?_ (fun u : Fin 3 => ?_) t <;>
        simp only [actualFiveMainColumns,Fin.lastCases_castSucc,Fin.lastCases_last,
          map_sum,map_mul,map_ofNat,map_pow,hx]
  · simp only [apply_ite (Polynomial.compRingHom S),hc,map_zero]

/-- All integral −11 terms lie in the order-sixteen tail after substitution.
The double correction actually has order twenty. -/
theorem integralCorrectedFive_det_comp (S : ℤ[X]) (hS : S.eval 0 = 1)
    (z : Fin 5 → Fin 11) (hz : Function.Injective z)
    (H : Fin 3 → Fin 11) (N : Finset (Fin 11)) (y0 y1 : Fin 11) :
    ∃ E : ℤ[X], (integralCorrectedFive z H N y0 y1).det.comp S =
      (actualFiveMainColumns S z H N y0 y1).det + X^16 * E := by
  rw [← Polynomial.coe_compRingHom_apply,RingHom.map_det]
  change ∃ E : ℤ[X], ((integralCorrectedFive z H N y0 y1).map
      (Polynomial.compRingHom S)).det = (actualFiveMainColumns S z H N y0 y1).det + X^16 * E
  rw [integralCorrectedFive_map,det_add_minority_corrections]
  obtain ⟨E0,h0⟩ := actual_tagged_one_correction_order S hS z hz H N y0 y1 false 100
  obtain ⟨E1,h1⟩ := actual_tagged_one_correction_order S hS z hz H N y0 y1 true 100
  have hd : (X : ℤ[X])^16 ∣
      (twoCorrectionColumns (actualFiveMainColumns S z H N y0 y1)
        z y0 y1 (shiftedCorrection S 100)).det :=
    dvd_trans (pow_dvd_pow _ (by decide : 16 ≤ 20))
      (two_shifted_correction_order (actualFiveMainColumns S z H N y0 y1) z y0 y1 S hS 100)
  obtain ⟨E2,h2⟩ := hd
  refine ⟨E0+E1+E2,?_⟩
  simp only [Bool.false_eq_true,ite_false,ite_true] at h0 h1
  rw [h0,h1,h2]
  ring

end RF.CyclicRootRoles.At22.ZeroRepeat
