module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.SkewPositive

open Polynomial
open scoped BigOperators

section Field

variable {F : Type*} [Field F]

/-- The three literal remainder coordinates on 1,T,T². -/
@[expose] def read (r : Fin 3 → F) (x : F) : F := r 0+r 1*x+r 2*x^2

/-- The source recurrence increases the exact power by one at every root of
the three-node polynomial. No choice of root or Fourier phase is made. -/
@[expose] def remainderStep (J Jstar P : F) (r : Fin 3 → F) : Fin 3 → F :=
  ![P*r 2,r 0-P*Jstar*r 2,r 1+J*r 2]

/-- Three coefficients for the iterated power remainder recurrence. -/
@[expose] def remainderPower (J Jstar P : F) : ℕ → Fin 3 → F
  | 0 => ![1,0,0]
  | n+1 => remainderStep J Jstar P (remainderPower J Jstar P n)

theorem read_remainderPower (J Jstar P x : F)
    (hx : x^3-J*x^2+P*Jstar*x-P = 0) (n : ℕ) :
    read (remainderPower J Jstar P n) x = x^n := by
  induction n with
  | zero => simp [read,remainderPower]
  | succ n ih =>
    have step (r : Fin 3 → F) : read (remainderStep J Jstar P r) x = read r x*x := by
      simp [read,remainderStep]
      linear_combination -r 2*hx
    rw [remainderPower,step,ih,pow_succ]

private theorem line_from_cross (R S : Fin 3 → F) (k i : Fin 3)
    (ki : k ≠ i) (kt : k ≠ 2) (it : i ≠ 2)
    (cross : R i*S 2 = R 2*S i) (indep : S i ≠ 0 ∨ S 2 ≠ 0) :
    ∃ a b : F, ∀ t, R t = (if k = t then a else 0)+b*S t := by
  classical
  have coeff : ∃ b : F, R i = b*S i ∧ R 2 = b*S 2 := by
    rcases indep with hin | htn
    · refine ⟨R i/S i, ?_, ?_⟩
      · field_simp [hin]
      · field_simp [hin]
        linear_combination -cross
    · refine ⟨R 2/S 2, ?_, ?_⟩
      · field_simp [htn]
        exact cross
      · field_simp [htn]
  obtain ⟨b,hi,ht⟩ := coeff
  refine ⟨R k-b*S k,b,?_⟩
  intro t
  have cases : t = k ∨ t = i ∨ t = 2 := by
    fin_cases k <;> fin_cases i <;> fin_cases t <;> simp_all
  rcases cases with rfl | rfl | rfl
  · simp
  · simpa [ki] using hi
  · simpa [kt] using ht

private theorem read_axis (k : Fin 3) (a x : F) :
    read (fun t => if k = t then a else 0) x = a*x^k.val := by
  fin_cases k <;> simp [read]

/-- Actual residual interpolation with no division by a designated
coordinate. A nonzero-coordinate branch is chosen only after independence. -/
theorem interpolate_residue (S : Finset F) (U : F[X]) (R T : Fin 3 → F)
    (k i : Fin 3) (j : ℕ) (ki : k ≠ i) (kt : k ≠ 2) (it : i ≠ 2)
    (hR : ∀ x ∈ S, U.eval x = read R x) (hT : ∀ x ∈ S, x^j = read T x)
    (cross : R i*T 2 = R 2*T i)
    (independent : ¬ ∃ c : F, ∀ x ∈ S, x^j = c*x^k.val) :
    ∃ a b : F, ∀ x ∈ S, U.eval x = a*x^k.val+b*x^j := by
  classical
  have nz : T i ≠ 0 ∨ T 2 ≠ 0 := by
    by_contra n
    have hi : T i = 0 := by by_contra h; exact n (Or.inl h)
    have ht : T 2 = 0 := by by_contra h; exact n (Or.inr h)
    apply independent
    refine ⟨T k,?_⟩
    intro x hx
    have only : T = fun t => if k = t then T k else 0 := by
      funext t
      have cases : t = k ∨ t = i ∨ t = 2 := by
        fin_cases k <;> fin_cases i <;> fin_cases t <;> simp_all
      rcases cases with rfl | rfl | rfl
      · simp
      · simpa [ki] using hi
      · simpa [kt] using ht
    rw [hT x hx,only,read_axis]
    simp
  obtain ⟨a,b,f⟩ := line_from_cross R T k i ki kt it cross nz
  refine ⟨a,b,?_⟩
  intro x hx
  have split : read R x = read (fun t => if k = t then a else 0) x + b*read T x := by
    unfold read
    rw [f 0,f 1,f 2]
    ring
  rw [hR x hx,split,read_axis,hT x hx]

/-- Produces the two signed physical-polynomial equations at the exact C/N
nodes. The minority has only the two original powers. If U is nonzero,
the pair cannot both vanish; the majority's structural degree checks are
separate, before converting these equations into an original left kernel. -/
theorem signed_from_interpolation (Cnodes Nnodes : Finset F) (U : F[X])
    (k j : ℕ) (a b : F) (two : (2 : F) ≠ 0)
    (hC : ∀ x ∈ Cnodes, U.eval x = 0)
    (hN : ∀ x ∈ Nnodes, U.eval x = a*x^k+b*x^j) (hU : U ≠ 0) :
    let B := C (a/2) * X^k + C (b/2) * X^j
    let A := U-B
    (∀ x ∈ Cnodes, A.eval x+B.eval x = 0) ∧
      (∀ x ∈ Nnodes, A.eval x-B.eval x = 0) ∧ (A ≠ 0 ∨ B ≠ 0) := by
  let B := C (a/2)*X^k + C (b/2)*X^j
  have evalB (x : F) : 2*(B.eval x) = a*x^k+b*x^j := by
    simp only [B,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    field_simp [two]
  change (∀ x ∈ Cnodes, (U-B).eval x+B.eval x = 0) ∧
    (∀ x ∈ Nnodes, (U-B).eval x-B.eval x = 0) ∧ (U-B ≠ 0 ∨ B ≠ 0)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Polynomial.eval_sub,hC x hx]
    ring
  · intro x hx
    rw [Polynomial.eval_sub,hN x hx,← evalB]
    ring
  · by_cases hb : B = 0
    · exact Or.inl (by simpa only [hb,sub_zero] using hU)
    · exact Or.inr hb

end Field

end RF.CyclicRootRoles.At22.SkewPositive
