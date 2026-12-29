module

public import Cyc22DigitsLabelCentralFlatQuadSevenIntegral
public import Cyc22ZeroRepeatSkewCyclicRecords

public section

open
  Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Seven.Low
    renaming atom → monomial

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Cyclic11

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.SkewPositive

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (phase phase_add phase_zero)
open scoped BigOperators

/-- Specialize the certified integer coefficient ring using the physical q
and one explicit row-times-column unit. This never replaces q. -/
@[expose] noncomputable def evaluate (q : C22ProjectiveRoot) (u : K) (A : Cyclic11) : ℂ :=
  ∑ e, (A e : ℂ)*phase q (u*e)

theorem eval_monomial (q : C22ProjectiveRoot) (u e : K) :
    evaluate q u (monomial e) = phase q (u*e) := by
  classical
  rw [evaluate,Finset.sum_eq_single e]
  · simp [monomial]
  · intro k _ h
    simp [monomial,h]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem eval_zero (q : C22ProjectiveRoot) (u : K) : evaluate q u nzero = 0 := by
  simp [evaluate,nzero]

theorem eval_plus (q : C22ProjectiveRoot) (u : K) (A B : Cyclic11) :
    evaluate q u (plus A B) = evaluate q u A + evaluate q u B := by
  simp only [evaluate,plus,Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem eval_minus (q : C22ProjectiveRoot) (u : K) (A B : Cyclic11) :
    evaluate q u (minus A B) = evaluate q u A - evaluate q u B := by
  simp only [evaluate,minus,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem eval_times (q : C22ProjectiveRoot) (u : K) (A B : Cyclic11) :
    evaluate q u (times A B) = evaluate q u A * evaluate q u B := by
  classical
  simp only [evaluate,times,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ k : K, (A j : ℂ)*(B k : ℂ)*phase q (u*(k+j)) := by
      let f : K → ℂ := fun e => (A j : ℂ)*(B (e-j) : ℂ)*phase q (u*e)
      calc
        _ = ∑ e, f e := rfl
        _ = ∑ k : K, f (k+j) := (Equiv.sum_comp (Equiv.addRight j) f).symm
        _ = _ := by simp only [f,add_sub_cancel_right]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_add,phase_add]
      ring

/-- Specialization commutes with the three-coordinate recurrence, at the
same coefficients and exponents for every literal signature. -/
theorem eval_groupPower (q : C22ProjectiveRoot) (u : K) (S : Signature)
    (n : ℕ) (d : Fin 3) :
    evaluate q u (groupPower S n d) =
      remainderPower (evaluate q u S.J) (evaluate q u (star S.J))
        (evaluate q u S.Kc) n d := by
  induction n generalizing d with
  | zero =>
    fin_cases d <;> simp [groupPower,remainderPower,eval_monomial,eval_zero,phase_zero]
  | succ n ih =>
    fin_cases d <;> simp [groupPower,remainderPower,groupStep,remainderStep,
      eval_times,eval_plus,eval_minus,ih,mul_assoc]

/-- Exact cross comparison at the original phase. The same q appears in all
four complex values, and the actual low/high minority powers are unchanged. -/
theorem native_specialized_cross (q : C22ProjectiveRoot) (u : K) (t : Fin 3) :
    let S := signature t
    let R := fun d => evaluate q u (groupRemainder S d)
    let T := remainderPower (evaluate q u S.J) (evaluate q u (star S.J))
      (evaluate q u S.Kc) (highPower t)
    R (comparisonIndex t)*T 2 = R 2*T (comparisonIndex t) := by
  have h := congrArg (evaluate q u) (group_cross t)
  rw [eval_times,eval_times,eval_groupPower,eval_groupPower] at h
  exact h

/-- Exact algebraic site gauge at the one supplied q. The integer range shift
can be chosen in oR; its residue has not been identified with another q. -/
theorem native_affine_phase (q : C22ProjectiveRoot) (oR oC scale m r c : K) :
    phase q ((oR+scale*r)*(oC+m*c)) =
      phase q ((scale*r)*oC) * phase q (oR*oC+oR*(m*c)) * phase q ((scale*m)*(r*c)) := by
  rw [← phase_add,← phase_add]
  congr 1
  ring

end RF.CyclicRootRoles.At22.SkewPositive
