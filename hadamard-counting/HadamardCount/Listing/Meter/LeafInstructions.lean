/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.PlanCheck
public import HadamardCount.Listing.Program.Stack

/-!
# The leaf check as word instructions

At a leaf of the pivot search, `test P D E Q` is the leaf check as an expression of
`Expr m`. It checks that each candidate entry times the denominator equals its numerator.
A certified plan has a positive denominator, so the equality implies exact division.
The test also checks that the candidate agrees with `Q` on the pivot rows and has Gram
matrix `G`. Its entries must lie in the alphabet and in `[-E, E]`.
`test_iff` shows that the test evaluates to `1` exactly when
`Plan.verify` holds, and `checked_eq` that `checked` is the leaf check `Plan.checked` with
the entry bound `E`. The reads of the pivot rows and of the coefficients are charged by the
factor `accessOps`.
-/

public section

namespace HadamardCount.Listing.Leaf
open Instructions


/-- Expression computing the `(i, j)` reconstructed numerator `∑ a, P.coeff i a * Q a j`. -/
@[expose] def num {m n : ℕ} (P : Plan m) (Q : ZMat P.r n) (i : Fin m) (j : Fin n) : Expr m :=
  .sum P.r (fun a => .bin .mul (.lit (P.coeff i a)) (.lit (Q a j)))
/-- Expression computing the `(i, j)` candidate entry by signed division of `num` by `P.den`. -/
@[expose] def cell {m n : ℕ} (P : Plan m) (Q : ZMat P.r n) (i : Fin m) (j : Fin n) : Expr m :=
  .bin .sdiv (num P Q i j) (.lit P.den)
/-- Expression computing entry `(i, j)` of the Gram matrix of the candidate reconstructed from
`Q`. -/
@[expose] def freshGram {m n : ℕ} (P : Plan m) (Q : ZMat P.r n) (i j : Fin m) : Expr m :=
  .sum n (fun k => .bin .mul (cell P Q i k) (cell P Q j k))
/-- Expression checking that `x` belongs to alphabet `D` and lies in `[-E, E]`. -/
@[expose] def bounded {m : ℕ} (D : Alphabet) (E : ℕ) (x : Expr m) : Expr m :=
  .bin .conj (letter D x) (.bin .conj (.bin .le (.lit (-(E:ℤ))) x) (.bin .le x .radius))

/-- Expression checking exact division, pivot-row agreement, Gram equality, and entry bounds
for the candidate reconstructed from `Q`. -/
@[expose] def test {m n : ℕ} (P : Plan m) (D : Alphabet) (E : ℕ) (Q : ZMat P.r n) : Expr m :=
  .bin .conj (.all m (fun i => .all n (fun j =>
    .bin .eq (.bin .mul (.lit P.den) (cell P Q i j)) (num P Q i j))))
  (.bin .conj (.all P.r (fun a => .all n (fun j => .bin .eq (cell P Q (P.row a) j) (.lit (Q a j)))))
  (.bin .conj (.all m (fun i => .all m (fun j => .bin .eq (freshGram P Q i j) (.atG i j))))
    (.all m (fun i => .all n (fun j => bounded D E (cell P Q i j))))))

@[simp] theorem eval_num {m n : ℕ} (P : Plan m) (E : ℕ) (G : ZMat m m) (Q : ZMat P.r n)
    (i : Fin m) (j : Fin n) : (num P Q i j).eval E G [] = P.numerator Q i j := by
  simp [num,Plan.numerator,Expr.eval,Op.act,Matrix.mul_apply]

@[simp] theorem eval_cell {m n : ℕ} (P : Plan m) (E : ℕ) (G : ZMat m m) (Q : ZMat P.r n)
    (i : Fin m) (j : Fin n) : (cell P Q i j).eval E G [] = P.candidate Q i j := by
  simp only [cell,Expr.eval,Op.act,eval_num,Plan.candidate]

@[simp] theorem eval_fresh {m n : ℕ} (P : Plan m) (E : ℕ) (G : ZMat m m) (Q : ZMat P.r n)
    (i j : Fin m) : (freshGram P Q i j).eval E G [] = rowGram (P.candidate Q) i j := by
  simp [freshGram,Expr.eval,Op.act,rowGram,Matrix.mul_apply]

private theorem eval_letter {m : ℕ} (D : Alphabet) (E : ℕ) (G : ZMat m m) (x : Expr m) :
    (letter D x).eval E G [] = 1 ↔ D.Allows (x.eval E G []) := by
  cases D <;> simp only [letter, eval_disj_iff,eval_eq_iff,eval_lit,Alphabet.Allows,iff_self]

/-- Multiplication evaluates to the product of the two operands. -/
theorem eval_mul {m : ℕ} (E : ℕ) (G : ZMat m m) (x y : Expr m) :
    (Expr.bin .mul x y).eval E G [] = x.eval E G []*y.eval E G [] := rfl

/-- The radius instruction evaluates to the clipped entry bound. -/
theorem eval_rad {m : ℕ} (E : ℕ) (G : ZMat m m) :
    (Expr.radius : Expr m).eval E G [] = (E:ℤ) := rfl

theorem test_iff {m n : ℕ} (P : Plan m) (D : Alphabet) (E : ℕ) (G : ZMat m m) (Q : ZMat P.r n) :
    (test P D E Q).eval E G []=1 ↔ P.verify D (some E) G Q (P.candidate Q) := by
  simp only [test,bounded,eval_conj_iff,eval_all_iff,eval_eq_iff,eval_le_iff,eval_mul,eval_letter,
    eval_rad,eval_lit,eval_num,eval_cell,eval_fresh,eval_atG]
  constructor
  · rintro ⟨hD,hR,hG,hB⟩
    exact ⟨Matrix.ext hD,Matrix.ext hR,Matrix.ext hG,hB⟩
  · rintro ⟨hD,hR,hG,hB⟩
    exact ⟨fun i j => congrArg (fun M : ZMat m n => M i j) hD,
      fun i j => congrArg (fun M : ZMat P.r n => M i j) hR,
      fun i j => congrArg (fun M : ZMat m m => M i j) hG,hB⟩

/-- Return the reconstructed `m × n` candidate matrix for `Q` if `test` evaluates to `1`, and
`none` otherwise. -/
@[expose] def checked {m n : ℕ} (P : Plan m) (D : Alphabet) (E : ℕ) (G : ZMat m m)
    (Q : ZMat P.r n) :
    Option (ZMat m n) :=
  if (test P D E Q).eval E G [] = 1 then some (Matrix.of fun i j =>
    (cell P Q i j).eval E G []) else none

theorem checked_eq {m n : ℕ} (P : Plan m) (D : Alphabet) (E : ℕ) (G : ZMat m m) (Q :
    ZMat P.r n) :
    checked P D E G Q = P.checked D (some E) G Q := by
  unfold checked Plan.checked; dsimp only
  by_cases h : (test P D E Q).eval E G []=1
  · rw [ite_eq_left h,ite_eq_left ((test_iff P D E G Q).mp h)]
    congr 1
  · rw [ite_eq_right h,ite_eq_right (fun ha => h ((test_iff P D E G Q).mpr ha))]

end HadamardCount.Listing.Leaf
