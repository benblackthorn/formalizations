module

public import BHChartProjectionOpeningStatement

import BHChartProjectionWeights
import Mathlib.NumberTheory.Real.Irrational

public section

noncomputable section

namespace BHChartProjection

open BHPrintedPair.P8 (base)

/-- A real number in the quadratic basis used for the doubled equations. -/
@[expose] def value (a b : ℚ) : ℝ := a + Real.sqrt 2 * b

private theorem value_zero (a b : ℚ) : value a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · subst b
      simpa [value] using h
    · exact False.elim (((irrational_sqrt_two.mul_ratCast hb).ratCast_add a).ne_zero h)
  · rintro ⟨rfl,rfl⟩
    simp [value]

private theorem value_inj {a b c d : ℚ} (h : value a b = value c d) : a = c ∧ b = d := by
  have e : value (a-c) (b-d) = 0 := by
    unfold value at *
    push_cast
    rw [mul_sub, sub_add_sub_comm, h, sub_self]
  simpa only [sub_eq_zero] using (value_zero _ _).mp e

/-- The column set before doubling. -/
abbrev Positions (keep : Fin 6 × Fin 6 → Bool) := {p : Fin 6 × Fin 6 // keep p}

/-- Interpret a doubled rational vector as a real array, extending by zero. -/
@[expose] def decode (keep : Fin 6 × Fin 6 → Bool) (x : Bool × Positions keep → ℚ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if h : keep (i,j) then
    value (x (false,⟨(i,j),h⟩)) (x (true,⟨(i,j),h⟩)) else 0

theorem decode_on (keep) (x : Bool × Positions keep → ℚ) (p : Positions keep) :
    decode keep x p.val.1 p.val.2 = value (x (false,p)) (x (true,p)) := by
  simp [decode, p.property]

theorem decode_injective (keep) : Function.Injective (decode keep) := by
  intro x y h
  funext c
  rcases c with ⟨b,p⟩
  have e := congrArg (fun X : Matrix (Fin 6) (Fin 6) ℝ => X p.val.1 p.val.2) h
  simp only [decode_on] at e
  cases b
  · exact (value_inj e).1
  · exact (value_inj e).2

private theorem all_sum (i k : Fin 6) (s : Bool) (X : Matrix (Fin 6) (Fin 6) ℝ) :
    (∑ p : Fin 6 × Fin 6, value (block false i k s p) (block true i k s p) * X p.1 p.2)
      = splitRow X i k s := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let W := (weight false i k j s : ℝ) + Real.sqrt 2 * weight true i k j s
  have e (a : Fin 6) :
      value (block false i k s (a,j)) (block true i k s (a,j)) * X a j =
      (if a = i then W * X a j else 0) - (if a = k then W * X a j else 0) := by
    simp only [value, block, W]
    split_ifs <;> push_cast <;> ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib]
  simp [W, mul_sub]

private theorem split_decode (keep) (x : Bool × Positions keep → ℚ) (i k : Fin 6) (s : Bool) :
    splitRow (decode keep x) i k s =
    ∑ p : Positions keep, value (block false i k s p.val) (block true i k s p.val) *
      value (x (false,p)) (x (true,p)) := by
  rw [← all_sum, ← Fintype.sum_subtype_add_sum_subtype (fun p => keep p = true)]
  have vanish (p : {p // ¬keep p = true}) : decode keep x p.val.1 p.val.2 = 0 := by
    simp [decode, p.property]
  simp only [vanish, mul_zero, Finset.sum_const_zero, add_zero, decode_on]

private theorem doubled_eval (keep) (x : Bool × Positions keep → ℚ)
    (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) (s : Bool) :
    value (((doubledOn keep).mulVec x) (false,p,s)) (((doubledOn keep).mulVec x) (true,p,s)) =
      splitRow (decode keep x) p.val.1 p.val.2 s := by
  rw [split_decode]
  simp only [value, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_bool, doubledOn, Matrix.of_apply, ite_true, ite_false, Bool.false_eq_true,
    Rat.cast_add, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem doubled_iff (keep) (x : Bool × Positions keep → ℚ) :
    (doubledOn keep).mulVec x = 0 ↔
      decode keep x ∈ BHPrintedPair.P8.rows Complex.ofRealHom base := by
  rw [rows_iff]
  constructor
  · intro h i k lt s
    rw [← doubled_eval keep x ⟨(i,k),lt⟩ s, h]
    simp [value]
  · intro h
    funext r
    rcases r with ⟨b,p,s⟩
    have q := (value_zero _ _).mp ((doubled_eval keep x p s).trans (h _ _ p.property s))
    cases b
    · exact q.1
    · exact q.2

end BHChartProjection
end
