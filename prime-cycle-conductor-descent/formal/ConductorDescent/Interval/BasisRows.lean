module

public import ConductorDescent.Interval.MotionEdges

/-!
# Integer equations on the labels

Apply the same coefficient row in the alphabet and in the integer lattice.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {I : Type} [Fintype I] {E : Type} [AddCommGroup E]

/-- Coefficients of one comparison, in unrestricted or reduced coordinates. -/
abbrev Row (I : Type) := I → ℤ

/-- Apply integer coefficients to a vector in any additive abelian group. -/
@[expose]
def eval (r : Row I) (x : I → E) : E := ∑ i, r i • x i

theorem eval_sub (r s : Row I) (x : I → E) : eval (r - s) x = eval r x - eval s x := by
  simp [eval, sub_smul, sum_sub_distrib]

theorem eval_zero (x : I → E) : eval (0 : Row I) x = 0 := by simp [eval]

theorem eval_at [DecidableEq I] (i : I) (x : I → E) : eval ((1 : Matrix I I ℤ) i) x = x i := by
  simp [eval, Matrix.one_apply, ite_smul]

theorem eval_smul (n : ℤ) (r : Row I) (x : I → E) :
    eval (n • r) x = n • eval r x := by
  simp [eval, smul_sum, mul_smul]

theorem eval_columns {J : Type} [Fintype J] (r : Row I) (z : J → Row I)
    (u : J → E) : eval r (fun i => ∑ j, z j i • u j) = ∑ j, eval r (z j) • u j := by
  simp only [eval, smul_sum, sum_smul, zsmul_eq_mul, mul_smul]
  exact sum_comm

/-- Label vectors that are combinations of integral solutions of R. -/
@[expose]
def Generated {k : ℕ} (p : ℕ) (R : Row I → Prop) (x : I → Label k) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (z : J → Row I) (u : J → Label k),
    (∀ j r, R r → eval r (z j) = 0) ∧ ∀ i, p • (∑ j, z j i • u j) = x i

end ConductorDescent.Interval.Basis
