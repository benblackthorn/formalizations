module

public import Cyc22BandEightOneRepeatIntegralBordered
public import Cyc22ZeroRepeatIntegralMainOrder
public import Mathlib.Algebra.Polynomial.Taylor

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Matrix Polynomial
open scoped BigOperators
open ZeroRepeat (integralAddress)
open RF.CyclicRootRoles.At22.ZeroRepeat
  (integralLong integral_long_order actual_four_power_minor_order fourPowerBank
    elevenCorrection shiftedCorrection shifted_correction_order integral_correction_comp)

noncomputable section

private def fillLast (S : ℤ[X]) {Z H : Finset K}
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) (g : Fin 5 → ℤ[X]) :
    Matrix (Fin 5) (Fin 5) ℤ[X] :=
  fun i j => Fin.lastCases (g i) (fun k => longPower S (z i).val (a k).val) j

private theorem fill_update (S : ℤ[X]) {Z H : Finset K}
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) (g : Fin 5 → ℤ[X]) :
    fillLast S z a g = (fillLast S z a 0).updateCol 4 g := by
  apply Matrix.ext
  intro i j
  fin_cases j <;> rfl

private theorem fill_add (S : ℤ[X]) {Z H : Finset K}
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) (f g : Fin 5 → ℤ[X]) :
    (fillLast S z a (f+g)).det = (fillLast S z a f).det+(fillLast S z a g).det := by
  rw [fill_update _ _ _ (f+g),Matrix.det_updateCol_add,← fill_update,← fill_update]

private theorem fill_smul (S : ℤ[X]) {Z H : Finset K}
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) (s : ℤ[X]) (g : Fin 5 → ℤ[X]) :
    (fillLast S z a (s • g)).det = s*(fillLast S z a g).det := by
  rw [fill_update _ _ _ (s • g),Matrix.det_updateCol_smul,← fill_update]

private theorem fill_sum {I : Type*} (S : ℤ[X]) {Z H : Finset K}
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) (s : Finset I) (g : I → Fin 5 → ℤ[X]) :
    (fillLast S z a (∑ j ∈ s,g j)).det = ∑ j ∈ s,(fillLast S z a (g j)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := fill_smul S z a (0 : ℤ[X]) (0 : Fin 5 → ℤ[X])
    simpa only [zero_smul,zero_mul] using h
  | @insert j s hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,fill_add,ih]

/-- Each exact shifted short difference still vanishes at the origin when
the exponential argument itself has constant term one. -/
private theorem short_order (S : ℤ[X]) (hS : S.eval 0 = 1) (h l r v : K) :
    X ∣ borderShort S h l r v := by
  rw [X_dvd_iff,coeff_zero_eq_eval_zero]
  simp [borderShort,clearPhase,hS]

private theorem long_five (S : ℤ[X]) (hS : S.eval 0 = 1) {Z H : Finset K}
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) (v : K) :
    X^10 ∣ (fillLast S z a (fun i => longPower S (z i).val v)).det := by
  let z' : Fin 5 → Fin 11 := fun i => integralAddress (z i).val
  let L : Fin 5 → Fin 11 := Fin.lastCases (integralAddress v)
    (fun j => integralAddress (a j).val)
  have read : fillLast S z a (fun i => longPower S (z i).val v) =
      (fun i j => integralLong S z' (L j) i : Matrix (Fin 5) (Fin 5) ℤ[X]) := by
    apply Matrix.ext
    intro i j
    fin_cases j <;> rfl
  rw [read]
  exact integral_long_order S hS z' L

private theorem main_order (S : ℤ[X]) (hS : S.eval 0 = 1) {Z H : Finset K}
    (N : Finset K) (h l r : K) (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    X^11 ∣ (fillLast S z a (fun i => borderMain S N h l r (z i).val)).det := by
  classical
  have repr : (fun i => borderMain S N h l r (z i).val) =
      ∑ v ∈ N.erase h, (2*borderShort S h l r v) • (fun i => longPower S (z i).val v) := by
    funext i
    rw [Finset.sum_apply]
    unfold borderMain
    exact Finset.sum_congr rfl fun _ _ => by simp [Pi.smul_apply,smul_eq_mul]; ring
  rw [repr,fill_sum]
  apply Finset.dvd_sum
  intro v _
  rw [fill_smul]
  have short : X ∣ (2 : ℤ[X])*borderShort S h l r v :=
    dvd_mul_of_dvd_right (short_order S hS h l r v) _
  have long := long_five S hS z a v
  change X^(1+10) ∣ _
  rw [pow_add,pow_one]
  exact mul_dvd_mul short long

private theorem cofactor_order (S : ℤ[X]) (hS : S.eval 0 = 1) {Z H : Finset K}
    (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) (g : Fin 5 → ℤ[X]) (i : Fin 5) :
    X^6 ∣ ((fillLast S z a g).submatrix i.succAbove (4 : Fin 5).succAbove).det := by
  let z' : Fin 4 → Fin 11 := fun j => integralAddress (z (i.succAbove j)).val
  let a' : Fin 4 → Fin 11 := fun j => integralAddress (a j).val
  have read : (fillLast S z a g).submatrix i.succAbove (4 : Fin 5).succAbove =
      (fourPowerBank S z').submatrix id a' := by
    apply Matrix.ext
    intro t k
    fin_cases k <;> rfl
  rw [read]
  exact actual_four_power_minor_order S hS z' a'

/-- Every integral correction summand is X^10 times a genuine size-four
cofactor of order ≥6. This proof needs no distinctness of the short hits. -/
private theorem integral_repeat_correction_order (S : ℤ[X]) (hS : S.eval 0 = 1) {Z H : Finset K}
    (h l r : K) (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    X^16 ∣ (fillLast S z a (fun i =>
      shiftedCorrection S 100*borderCorrectionBasis S h l r (z i).val)).det := by
  rw [Matrix.det_succ_column _ 4]
  apply Finset.dvd_sum
  intro i _
  have coeff : X^10 ∣
      (fillLast S z a (fun i =>
        shiftedCorrection S 100*borderCorrectionBasis S h l r (z i).val)) i 4 := by
    change X^10 ∣ shiftedCorrection S 100*borderCorrectionBasis S h l r (z i).val
    exact dvd_mul_of_dvd_left (shifted_correction_order S hS 100) _
  have tail := cofactor_order S hS z a
    (fun k => shiftedCorrection S 100 * borderCorrectionBasis S h l r (z k).val) i
  change X^(10+6) ∣ _
  rw [pow_add,mul_assoc]
  exact dvd_mul_of_dvd_right (mul_dvd_mul coeff tail) _

private theorem border_comp (S : ℤ[X]) {Z H : Finset K}
    (N : Finset K) (h l r : K) (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    (integralBordered N h l r z a).map (compRingHom S) =
      fillLast S z a (fun i => borderMain S N h l r (z i).val +
        shiftedCorrection S 100*borderCorrectionBasis S h l r (z i).val) := by
  apply Matrix.ext
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · have sh : (compRingHom S) (shiftedCorrection X 100) = shiftedCorrection S 100 := by
      rw [← integral_correction_comp X 100,comp_X]
      exact integral_correction_comp S 100
    simp only [integralBordered,fillLast,Matrix.map_apply,Fin.lastCases_last,
      map_add,map_mul,sh,borderMain,map_sum,map_ofNat,borderShort,map_sub,
      borderCorrectionBasis,longPower,clearPhase,map_pow]
    split_ifs <;> simp [X_comp]
  · simp [integralBordered,fillLast,longPower,X_comp]

/-- Actual translated integral determinant has order at least eleven.
Main terms have order 10+1 and correction alone has order 10+6. -/
theorem integralBordered_taylor_order {Z H : Finset K}
    (N : Finset K) (h l r : K) (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    X^11 ∣ ((integralBordered N h l r z a).det).taylor 1 := by
  let S : ℤ[X] := X+C 1
  have hS : S.eval 0 = 1 := by simp [S]
  rw [taylor_apply]
  change X^11 ∣ (compRingHom S) (integralBordered N h l r z a).det
  rw [RingHom.map_det,RingHom.mapMatrix_apply,border_comp]
  change X^11 ∣ (fillLast S z a
    ((fun i => borderMain S N h l r (z i).val) +
     (fun i => shiftedCorrection S 100*borderCorrectionBasis S h l r (z i).val))).det
  rw [fill_add]
  exact dvd_add (main_order S hS N h l r z a)
    (dvd_trans (pow_dvd_pow X (by decide : 11 ≤ 16))
      (integral_repeat_correction_order S hS h l r z a))

/-- Undo Taylor translation using the same integer quotient, to feed the
existing primitive-eleven normalized coefficient theorem. -/
theorem integralBordered_factor {Z H : Finset K}
    (N : Finset K) (h l r : K) (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    ∃ R : ℤ[X], (integralBordered N h l r z a).det = (X-1)^11*R := by
  obtain ⟨T,hT⟩ := integralBordered_taylor_order N h l r z a
  refine ⟨T.taylor (-1),?_⟩
  have E := congrArg (fun q : ℤ[X] => q.taylor (-1)) hT
  change (((integralBordered N h l r z a).det).taylor 1).taylor (-1) =
    (X^11*T).taylor (-1) at E
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X] at E
  simpa only [C_neg,C_1,sub_eq_add_neg] using E

/-- Read the actual correction and the exact ordered main summands under any
integer polynomial substitution with constant coefficient one. -/
theorem integralBordered_comp_split {Z H : Finset K}
    (S : ℤ[X]) (hS : S.eval 0 = 1)
    (N : Finset K) (h l r : K) (z : Fin 5 ≃ ↥Z) (a : Fin 4 ≃ ↥H) :
    ∃ D : ℤ[X], X^16 ∣ D ∧
      (integralBordered N h l r z a).det.comp S =
        (∑ v ∈ N.erase h, (2*borderShort S h l r v) *
          Matrix.det (fun i j : Fin 5 => longPower S (z i).val
            (Fin.lastCases v (fun k => (a k).val) j))) + D := by
  classical
  refine ⟨_,integral_repeat_correction_order S hS h l r z a,?_⟩
  change (compRingHom S) (integralBordered N h l r z a).det = _
  rw [RingHom.map_det,RingHom.mapMatrix_apply,border_comp]
  change (fillLast S z a
    ((fun i => borderMain S N h l r (z i).val) +
     (fun i => shiftedCorrection S 100*borderCorrectionBasis S h l r (z i).val))).det = _
  rw [fill_add]
  congr 1
  have repr : (fun i => borderMain S N h l r (z i).val) =
      ∑ v ∈ N.erase h, (2*borderShort S h l r v) • (fun i => longPower S (z i).val v) := by
    funext i
    rw [Finset.sum_apply]
    unfold borderMain
    exact Finset.sum_congr rfl fun _ _ => by simp [Pi.smul_apply,smul_eq_mul]; ring
  rw [repr,fill_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [fill_smul]
  apply congrArg (fun D : Matrix (Fin 5) (Fin 5) ℤ[X] => (2*borderShort S h l r v) * D.det)
  apply Matrix.ext
  intro i j
  fin_cases j <;> rfl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
