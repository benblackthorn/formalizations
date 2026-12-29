module

public import RFW8NestedSignedApprox
import Mathlib.Algebra.BigOperators.Fin

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace RF.Central11.W8Nested

open scoped BigOperators
open Polynomial
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
  (w8NestedAnalyticSum)

/-- Four elementary symmetric coefficients of a quartic. -/
structure FourCode where
  /-- First elementary symmetric coefficient of the quartic. -/
  e1 : K
  /-- Second elementary symmetric coefficient of the quartic. -/
  e2 : K
  /-- Third elementary symmetric coefficient of the quartic. -/
  e3 : K
  /-- Fourth elementary symmetric coefficient of the quartic. -/
  e4 : K

/-- Compute the elementary symmetric coefficients from four roots. -/
@[expose] def actualFour (c : Fin 4 → K) : FourCode :=
  ⟨c 0+c 1+c 2+c 3,
    c 0*c 1+c 0*c 2+c 0*c 3+c 1*c 2+c 1*c 3+c 2*c 3,
    c 0*c 1*c 2+c 0*c 1*c 3+c 0*c 2*c 3+c 1*c 2*c 3,
    c 0*c 1*c 2*c 3⟩

/-- Update the elementary symmetric coefficients when adjoining a fifth root. -/
@[expose] def actualAppend (u : FourCode) (v : K) : FiveCode :=
  ⟨u.e1+v,u.e2+v*u.e1,u.e3+v*u.e2,u.e4+v*u.e3,v*u.e4⟩

/-- Compute the five elementary symmetric coefficients of the roots. -/
@[expose] def actualFive (p : Fin 5 → K) : FiveCode :=
  actualAppend (actualFour (fun i => p i.castSucc)) (p (Fin.last 4))

/-- Value of the monic quartic encoded by four symmetric coefficients. -/
@[expose] def quarticEval (u : FourCode) (v : K) : K :=
  v^4-u.e1*v^3+u.e2*v^2-u.e3*v+u.e4

/-- Value of the monic quintic encoded by five symmetric coefficients. -/
@[expose] def quinticEval (u : FiveCode) (v : K) : K :=
  v^5-u.e1*v^4+u.e2*v^3-u.e3*v^2+u.e4*v-u.e5

theorem quartic_eval_product (c : Fin 4 → K) (v : K) :
    quarticEval (actualFour c) v=∏ i : Fin 4,(v-c i) := by
  simp [quarticEval,actualFour,Fin.prod_univ_succ]; ring

theorem appended_eval_factor (u : FourCode) (v x : K) :
    quinticEval (actualAppend u v) x = (x-v)*quarticEval u x := by
  simp [quinticEval,actualAppend,quarticEval]; ring

theorem actual_four_root (c : Fin 4 → K) (i : Fin 4) :
    quarticEval (actualFour c) (c i)=0 := by
  rw [quartic_eval_product]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem appended_actual_root (c : Fin 4 → K) (v : K) (i : Fin 5) :
    (appendKey c v i)^5=(actualAppend (actualFour c) v).e1*(appendKey c v i)^4-
      (actualAppend (actualFour c) v).e2*(appendKey c v i)^3+
      (actualAppend (actualFour c) v).e3*(appendKey c v i)^2-
      (actualAppend (actualFour c) v).e4*appendKey c v i+
      (actualAppend (actualFour c) v).e5 := by
  have hz : quinticEval (actualAppend (actualFour c) v) (appendKey c v i)=0 := by
    rw [appended_eval_factor]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [appendKey,Fin.lastCases_last,sub_self,zero_mul]
    · simp [appendKey,actual_four_root]
  unfold quinticEval at hz
  calc
    _ = quinticEval (actualAppend (actualFour c) v) (appendKey c v i) +
      ((actualAppend (actualFour c) v).e1*(appendKey c v i)^4-
        (actualAppend (actualFour c) v).e2*(appendKey c v i)^3+
        (actualAppend (actualFour c) v).e3*(appendKey c v i)^2-
        (actualAppend (actualFour c) v).e4*appendKey c v i+
        (actualAppend (actualFour c) v).e5) := by unfold quinticEval; ring
    _ = _ := by
      rw [show quinticEval (actualAppend (actualFour c) v) (appendKey c v i)=0 from hz,
        zero_add]

theorem actual_five_root (p : Fin 5 → K) (i : Fin 5) :
    (p i)^5=(actualFive p).e1*(p i)^4-(actualFive p).e2*(p i)^3+
      (actualFive p).e3*(p i)^2-(actualFive p).e4*p i+(actualFive p).e5 := by
  have eq (j : Fin 5) :
      appendKey (fun i : Fin 4 => p i.castSucc) (p (Fin.last 4)) j=p j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rfl
    · simp only [appendKey,Fin.lastCases_castSucc]
  simpa only [actualFive,eq] using
    appended_actual_root (fun i : Fin 4 => p i.castSucc) (p (Fin.last 4)) i

/-- The actual normalized analytic zero implies vanishing ordinary
formal polynomial coefficients through relative order six. No scalar
classification, normalized table or physical rank has been assumed. -/
theorem actual_formal_signed_order {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (p : Fin 5 → K) (c : Fin 4 → K) (h : K) (inj : Function.Injective p)
    (zero : w8NestedAnalyticSum w h p c=0) :
    (X : K[X])^18 ∣ formalSigned p c h := by
  have raw := shifted_signed_mod21 hw p c h zero
  have approx := signed_approx_div18 (actualFive p) (actualAppend (actualFour c) (-1))
    (actualAppend (actualFour c) 1) p c h inj (actual_five_root p)
      (appended_actual_root c (-1)) (appended_actual_root c 1) raw
  rw [approximate_signed_comp] at approx
  exact compose_linear_preserves_order _ _ _ truncated_log_coeff_zero
    truncated_log_coeff_one approx

end RF.Central11.W8Nested
