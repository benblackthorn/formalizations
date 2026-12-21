module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorDiagonalBoundCore

/-!
# Bounds on the tensor-network diagonal

An estimate uses either a monomial in the scale parameters or two raised to
such a monomial. Each operation combines estimates for a specific arithmetic
expression. The closing lemmas require a proof of the grade checks.
For concrete grades, `rfl` proves the checks by reduction.
-/

public section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

open BoundCore

/-- Order by degree and then by coefficient, with zero first. The comparison
selects a candidate grade. Its validity is checked separately. -/
@[expose] def before (a b : G) : Bool :=
  decide (a.c = 0 ∨ b.c > 0 ∧ (a.n < b.n ∨ a.n = b.n ∧
    (a.b < b.b ∨ a.b = b.b ∧ (a.t < b.t ∨ a.t = b.t ∧ a.c ≤ b.c))))

/-- Choose a common degree and coefficients for adding two grades. -/
@[expose] def align (up : Bool) (a b : G) : G × ℕ × ℕ :=
  let coefficient (g : G) := if up && g.c != 0 then 1 else 0
  if a.n == b.n && a.b == b.b && a.t == b.t then (a, a.c, b.c)
  else if before a b then (b, coefficient a, b.c)
  else (a, a.c, coefficient b)

noncomputable section

/-- Evaluates `g` at scale `s`, returning `2 ^ v s g` if `log` is true and `v s g` otherwise. -/
@[expose] def value (s : Scale) (log : Bool) (g : G) : ℕ :=
  if log then 2 ^ v s g else v s g

/-- Returns `a.leCheck b` when `up` is true and `b.leCheck a` otherwise. -/
@[expose] def fits (up : Bool) (a b : G) : Bool :=
  if up then a.leCheck b else b.leCheck a

private theorem fits_sound {s : Scale} {log up : Bool} {a b : G} (h : fits up a b = true) :
    R up (value s log a) (value s log b) := by
  cases up <;> cases log
  · exact le_of_check s h
  · exact R_two false _ _ (le_of_check s h)
  · exact le_of_check s h
  · exact R_two true _ _ (le_of_check s h)

/-- A grade and its arithmetic side condition, independent of the scale and the hypotheses. -/
structure GradeCheck where
  /-- Candidate monomial grade in `G`, interpreted linearly or as a base-2 exponent. -/
  grade : G
  /-- Boolean arithmetic side condition needed to obtain the bound from an `Estimate`. -/
  valid : Bool

namespace GradeCheck

/-- Construct a `GradeCheck` with grade `g` and `valid = true`. -/
@[expose] def exactGrade (g : G) : GradeCheck := ⟨g, true⟩

/-- Replaces the grade by `g` and conjoins the old side condition with `fits up a.grade g`. -/
@[expose] def widen (up : Bool) (a : GradeCheck) (g : G) : GradeCheck :=
  ⟨g, a.valid && fits up a.grade g⟩

/-- Multiplies the monomial grades and conjoins their Boolean side conditions. -/
@[expose] def product (a b : GradeCheck) : GradeCheck :=
  ⟨a.grade.mul b.grade, a.valid && b.valid⟩

/-- Raise `a.grade` to the `k`-th power while preserving `a.valid`. -/
@[expose] def power (a : GradeCheck) (k : ℕ) : GradeCheck :=
  ⟨a.grade.pow k, a.valid⟩

/-- Adds coefficients after aligning the two grades and conjoins their widening conditions. -/
@[expose] def sum (up : Bool) (a b : GradeCheck) : GradeCheck :=
  let plan := align up a.grade b.grade
  let g := plan.1
  let p := plan.2.1
  let q := plan.2.2
  ⟨g.coef (p + q), (a.widen up (g.coef p)).valid && (b.widen up (g.coef q)).valid⟩

/-- Upper log-scale sum grade: pick `before`-maximal `g`, add `1` to `g.c`, widen both to `g`. -/
@[expose] def logSum (a b : GradeCheck) : GradeCheck :=
  let g := if before a.grade b.grade then b.grade else a.grade
  ⟨g.coef (g.c + 1), (a.widen true g).valid && (b.widen true g).valid⟩

/-- Log-scale grade `⟨0, 0, 0, k⟩` for `c`: `valid` is `c ≤ 2 ^ k` if `up` else `2 ^ k ≤ c`. -/
@[expose] def logLiteral (up : Bool) (c k : ℕ) : GradeCheck :=
  ⟨⟨0, 0, 0, k⟩, if up then decide (c ≤ 2 ^ k) else decide (2 ^ k ≤ c)⟩

end GradeCheck

/-- If `a.valid = true`, `value s log a.grade` bounds `x` from above when `up = true`
and from below when `up = false`. -/
@[expose] def Estimate (s : Scale) (log up : Bool) (x : ℕ) (a : GradeCheck) : Prop :=
  a.valid = true → R up x (value s log a.grade)

namespace Estimate

variable {s : Scale} {log up : Bool} {x y : ℕ} {a b : GradeCheck}

theorem lit (c : ℕ) : Estimate s false up c (.exactGrade ⟨0, 0, 0, c⟩) :=
  fun _ => R_of_eq up _ _ (v_lit s c)

theorem block (b : ℕ) : Estimate s false up (s.B b) (.exactGrade ⟨0, b, 0, 1⟩) :=
  fun _ => R_of_eq up _ _ (v_B s b)

theorem rounds : Estimate s false up s.T (.exactGrade ⟨0, 0, 1, 1⟩) :=
  fun _ => R_of_eq up _ _ (v_T s)

theorem processors : Estimate s false up s.N (.exactGrade ⟨1, 0, 0, 1⟩) :=
  fun _ => R_of_eq up _ _ (v_N s)

theorem logBlock (b : ℕ) : Estimate s true up (s.B b) (.exactGrade ⟨0, 0, 1, b⟩) :=
  fun _ => R_of_eq up _ _ (L_B s b)

theorem logProcessors : Estimate s true up s.N (.exactGrade ⟨0, 1000000, 0, 1⟩) :=
  fun _ => R_of_eq up _ _ (L_N s)

theorem logLit (c k : ℕ) : Estimate s true up c (.logLiteral up c k) := by
  cases up
  · exact L_lit_lo s c k
  · exact L_lit_hi s c k

theorem exp (ha : Estimate s false up x a) : Estimate s true up (2 ^ x) a :=
  fun h => R_two up _ _ (ha h)

theorem ofLe (h : x ≤ y) (ha : Estimate s log true y a) : Estimate s log true x a :=
  fun hc => Nat.le_trans h (ha hc)

theorem ofGe (h : y ≤ x) (ha : Estimate s log false y a) : Estimate s log false x a :=
  fun hc => Nat.le_trans (ha hc) h

private theorem widen (ha : Estimate s log up x a) (g : G) :
    Estimate s log up x (a.widen up g) := fun h => by
  have ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp h
  exact R_trans up _ _ _ (ha hv) (fits_sound hf)

theorem mul (ha : Estimate s false up x a) (hb : Estimate s false up y b) :
    Estimate s false up (x * y) (a.product b) := fun h => by
  have ⟨hv, hw⟩ := Bool.and_eq_true_iff.mp h
  exact R_mul s up x y _ _ (ha hv) (hb hw)

theorem pow (ha : Estimate s false up x a) (k : ℕ) :
    Estimate s false up (x ^ k) (a.power k) :=
  fun h => R_pow s up x k _ (ha h)

theorem logPow (ha : Estimate s true up x a) (hb : Estimate s false up y b) :
    Estimate s true up (x ^ y) (a.product b) := fun h => by
  have ⟨hv, hw⟩ := Bool.and_eq_true_iff.mp h
  exact L_pow s up x y _ _ (ha hv) (hb hw)

theorem add (ha : Estimate s false up x a) (hb : Estimate s false up y b) :
    Estimate s false up (x + y) (a.sum up b) := fun h => by
  let plan := align up a.grade b.grade
  let g := plan.1
  let p := plan.2.1
  let q := plan.2.2
  have ⟨hv, hw⟩ := Bool.and_eq_true_iff.mp h
  exact R_add s up x y g p q (widen ha (g.coef p) hv) (widen hb (g.coef q) hw)

theorem logMul (ha : Estimate s true up x a) (hb : Estimate s true up y b) :
    Estimate s true up (x * y) (a.sum up b) := fun h => by
  let plan := align up a.grade b.grade
  let g := plan.1
  let p := plan.2.1
  let q := plan.2.2
  have ⟨hv, hw⟩ := Bool.and_eq_true_iff.mp h
  exact L_mul s up x y g p q (widen ha (g.coef p) hv) (widen hb (g.coef q) hw)

theorem logAdd (ha : Estimate s true true x a) (hb : Estimate s true true y b) :
    Estimate s true true (x + y) (a.logSum b) := fun h => by
  let g := if before a.grade b.grade then b.grade else a.grade
  have ⟨hv, hw⟩ := Bool.and_eq_true_iff.mp h
  exact (L_add x y _ (widen ha g hv) (widen hb g hw)).trans (R_two true _ _ (v_succ_le s g))

end Estimate

theorem le (s : Scale) {log : Bool} {x y : ℕ} {a b : GradeCheck}
    (ha : Estimate s log true x a) (hb : Estimate s log false y b)
    (h : (a.valid && b.valid && fits true a.grade b.grade) = true) : x ≤ y := by
  simp only [Bool.and_eq_true] at h
  have hab : value s log a.grade ≤ value s log b.grade := fits_sound (up := true) h.2
  exact (ha h.1.1).trans (hab.trans (hb h.1.2))

theorem lt (s : Scale) {log : Bool} {x y : ℕ} {a b : GradeCheck}
    (ha : Estimate s log true x a) (hb : Estimate s log false y b)
    (h : (a.valid && b.valid && dom a.grade b.grade) = true) : x < y := by
  simp only [Bool.and_eq_true] at h
  have hab : value s log a.grade < value s log b.grade := by
    have h' := lt_of_dom s a.grade b.grade h.2
    cases log
    · exact h'
    · exact two_lt h'
  exact (ha h.1.1).trans_lt (hab.trans_le (hb h.1.2))

end
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
