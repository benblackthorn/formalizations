module

public import ConductorDescent.Support.Nineteen.IntegerTrace
import ConductorDescent.Boundary.Conjugation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Equal signs and opposite signs in the common-prime identity
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

variable {k : ℕ} {A B : Row} {z w : ℂ}

private theorem no_opposites (odd : Odd k) (a : z ∈ roots k) (b : w ∈ roots k) :
    z + w ≠ 0 := by
  intro e
  have h : z ^ k = 1 := a
  rw [eq_neg_of_add_eq_zero_left e,odd.neg_pow,b] at h
  exact (by norm_num : (-1 : ℂ) ≠ 1) h

private theorem no_four (odd : Odd k) (a : z ∈ roots k) (b : w ∈ roots k) :
    z + star z + (w + star w) ≠ 0 := by
  intro e
  have unit (x : ℂ) (h : x ∈ roots k) : x * star x = 1 := by
    rw [star_eq_inv odd.pos.ne' h,mul_inv_cancel₀ (letter_ne_zero odd.pos.ne' h)]
  have zero : (z + w) * (z + star w) = 0 := by
    linear_combination z * e - unit z a + unit w b
  exact mul_ne_zero (no_opposites odd a b) (no_opposites odd a (star_letter b)) zero

private noncomputable def residual (z : ℂ) : ℂ := if z = 1 then 0 else z + star z

private theorem residual_eq (odd : Odd k) (a : z ∈ roots k) :
    residual z = 0 ↔ z = 1 := by
  unfold residual
  split
  · exact iff_of_true rfl ‹z = 1›
  exact iff_of_false (no_opposites odd a (star_letter a)) ‹z ≠ 1›

private theorem signed_ne (a : Signed A) : rowSum A ≠ 0 := by
  rcases a with e | e <;> simp [e]

private theorem peel (a : Signed A) (z : ℂ) :
    rowSum A * (z + star z) = 2 * (identityPhaseTerm A z : ℂ) + rowSum A * residual z := by
  by_cases h : z = 1
  · rcases a with e | e <;> norm_num [identityPhaseTerm,residual,e,h]
  simp [identityPhaseTerm,residual,h]

theorem corrected_signs (odd : Odd k) (a : Signed A) (b : Signed B)
    (hz : z ∈ roots k) (hw : w ∈ roots k)
    (e : rowSum A * (z + star z) + rowSum B * (w + star w) =
      2 * ((identityPhaseTerm A z : ℂ) + identityPhaseTerm B w)) :
    (rowSum A = rowSum B → z = 1 ∧ w = 1) ∧
    (rowSum A ≠ rowSum B → rowSum A * (z + star z) + rowSum B * (w + star w) = 0) := by
  have zero : rowSum A * residual z + rowSum B * residual w = 0 := by
    rw [peel a,peel b] at e
    linear_combination e
  have same : z = 1 ↔ w = 1 := by
    rw [← residual_eq odd hz,← residual_eq odd hw]
    constructor
    · intro h
      rw [h,mul_zero,zero_add] at zero
      exact (mul_eq_zero.mp zero).resolve_left (signed_ne b)
    intro h
    rw [h,mul_zero,add_zero] at zero
    exact (mul_eq_zero.mp zero).resolve_left (signed_ne a)
  constructor
  · intro equal
    by_cases h : z = 1
    · exact ⟨h,same.mp h⟩
    rw [← equal,← mul_add] at zero
    have cancel := (mul_eq_zero.mp zero).resolve_left (signed_ne a)
    rw [residual,residual,ite_eq_right h,ite_eq_right (mt same.mpr h)] at cancel
    exact (no_four odd hz hw cancel).elim
  intro unequal
  rw [e]
  by_cases h : z = 1
  · have h' := same.mp h
    rcases a with e | e <;> rcases b with f | f <;>
      first | exact (unequal (e.trans f.symm)).elim | norm_num [identityPhaseTerm,h,h',e,f]
  simp [identityPhaseTerm,h,mt same.mpr h]

theorem twice_real (a : Signed A) (b : Signed B) (z w : ℂ) :
    (rowSum A * (z + star z) + rowSum B * (w + star w)).re =
      2 * (rowSum A * z + rowSum B * w).re := by
  rcases a with e | e <;> rcases b with f | f <;>
    simp [e,f] <;> ring

end Order19

end ConductorDescent.Statements
