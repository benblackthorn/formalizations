module

public import ConductorDescent.Statements.NineteenCirculants
import ConductorDescent.Support.Nineteen.CirculantFacts
import ConductorDescent.Interval.NineteenFour
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Testing the two real forms on opposite linear combinations
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Finset

variable {Y : Time → ℤ}

/-- The real circulant is self-adjoint because inversion preserves the first row. -/
private theorem symmetric_form (h : SignedCirculant Y) (u v : Time → ℝ) :
    ∑ s, u s * applyReal Y v s = ∑ s, v s * applyReal Y u s := by
  simp only [applyReal,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have e := (h.2.2 (s⁻¹ * t)).1
  rw [mul_inv_rev,inv_inv] at e
  rw [e]
  ring

private theorem real_form (Y : Time → ℤ) (u : Time → ℝ) :
    ∑ s, ∑ t, u s * correctedKernel Y (s⁻¹ * t) * u t =
      ∑ s, u s * (40 * u s + 7 * Real.sqrt 5 * applyReal Y u s) := by
  refine sum_congr rfl fun s _ => ?_
  simp only [correctedKernel,inv_mul_eq_one,mul_add,add_mul,sum_add_distrib]
  congr 1
  · simp only [mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true]
    ring
  simp only [applyReal,mul_sum]
  exact sum_congr rfl fun t _ => by ring

private theorem difference (Y : Time → ℤ) (c : ℝ) (v : Time → ℝ) (s : Time) :
    applyReal Y (fun t => 40 * v t - c * applyReal Y v t) s =
      40 * applyReal Y v s - c * applyReal Y (applyReal Y v) s := by
  simp only [applyReal,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]

/-- Test the positive form on (40 I − c Y) v. The terms linear in Y
cancel in the second factor, leaving the same expression for c and −c. -/
private theorem test_form (Y : Time → ℤ) (c : ℝ)
    (q : ∀ x : Time → ℝ, 0 ≤ ∑ s, x s * (40 * x s + c * applyReal Y x s))
    (sq : c ^ 2 = 245) (v : Time → ℝ) :
    0 ≤ ∑ s, (40 * v s - c * applyReal Y v s) *
      (1600 * v s - 245 * applyReal Y (applyReal Y v) s) := by
  apply (q (fun t => 40 * v t - c * applyReal Y v t)).trans_eq
  refine sum_congr rfl fun s _ => ?_
  rw [difference,← sq]
  ring

private theorem square_of_positive (h : SignedCirculant Y)
    (hp : Positive (correctedKernel Y)) (hm : Positive (correctedKernel (-Y))) :
    SquareBound Y := by
  intro v
  let c := 7 * Real.sqrt 5
  have sq : c ^ 2 = 245 := by
    rw [show c = 7 * Real.sqrt 5 from rfl,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have pos := test_form Y c (fun x => (hp x).trans_eq (real_form _ x)) sq v
  have neg := test_form Y (-c) (by
    intro x
    have p := hm x
    rw [real_form] at p
    simpa only [c,applyReal,Pi.neg_apply,Int.cast_neg,mul_neg,sum_neg_distrib,neg_mul] using p)
    ((neg_sq _).trans sq) v
  have both := add_nonneg pos neg
  rw [← sum_add_distrib] at both
  have form : (∑ s, ((40 * v s - c * applyReal Y v s) *
      (1600 * v s - 245 * applyReal Y (applyReal Y v) s) +
      (40 * v s - -c * applyReal Y v s) *
      (1600 * v s - 245 * applyReal Y (applyReal Y v) s))) =
      400 * (320 * (∑ s, v s ^ 2) - 49 * ∑ s, v s * applyReal Y (applyReal Y v) s) := by
    simp only [mul_sum,mul_sub,← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [form,symmetric_form h v (applyReal Y v)] at both
  simp only [← pow_two] at both
  linarith only [both]

end Order19

/-- The two positive forms bound Y² and Y⁴. A nonzero signed row under
this bound would have exactly four nonzero entries. -/
theorem circulant_bounds_at_nineteen :
  ∀ Y, SignedCirculant Y →
    (Positive (correctedKernel Y) → Positive (correctedKernel (-Y)) → SquareBound Y) ∧
    squareRow Y 1 = ((Finset.univ.filter fun t => Y t ≠ 0).card : ℤ) ∧
    4 ∣ squareRow Y 1 ∧
    (SquareBound Y →
      (∀ x : Time → ℝ, 49 * ∑ t, (applyReal Y (applyReal Y x) t) ^ 2 ≤
        320 * ∑ t, (applyReal Y x t) ^ 2) ∧
      ((∃ t, Y t ≠ 0) → squareRow Y 1 = 4 ∧ ∃ a b, FourEntries Y a b)) := by
  intro Y h
  refine ⟨square_of_positive h,h.support,h.four_dvd,fun bound => ⟨fun x => bound _,?_⟩⟩
  intro some
  obtain ⟨a,b,p⟩ := h.data.four bound.integral some
  exact ⟨(square_identity Y).trans p.mass,a,b,four_iff.mpr p⟩

theorem circulant_bounds_at_nineteen_statement : CirculantBoundsAtNineteen :=
  circulant_bounds_at_nineteen

end ConductorDescent.Statements
