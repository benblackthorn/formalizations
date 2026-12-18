module

public import ConductorDescent.Interval.TriadTables
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree

/-!
# A nontrivial ring containing the root

Only the relation and nontriviality are needed. The
logarithm checks will themselves prove that all the
represented nonzero elements are units.
-/

public section

namespace ConductorDescent.Interval.Triad

universe u v

open Finset

open Polynomial

/-- The polynomial used for the ternary recurrence. -/
@[expose]
noncomputable def relation : (ZMod 3)[X] := X^6 - X - 1

/-- Ring used to justify logarithmic arithmetic. -/
abbrev R := AdjoinRoot relation

/-- The distinguished element generating the power table. -/
@[expose]
noncomputable def g : R := AdjoinRoot.root relation

theorem nontrivial : Nontrivial R := by
  apply AdjoinRoot.nontrivial
  have eq : relation.degree = 6 := by unfold relation; compute_degree!
  rw [eq]
  decide

theorem root : g^6 = g + 1 := by
  have h : aeval g relation = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  change aeval g (X^6 - X - 1 : (ZMod 3)[X]) = (0:R) at h
  rw [map_sub, map_sub, map_pow, aeval_X, map_one] at h
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp h) |>.trans (add_comm _ _)

/-- One ternary coefficient viewed in the quotient. -/
@[expose]
noncomputable def cast : ZMod 3 →+* R := AdjoinRoot.of relation

/-- The six ternary coordinates evaluated at the root. -/
@[expose]
noncomputable def eval (n : ℕ) : R :=
  cast (n % 3 : ℕ) + cast (n / 3 % 3 : ℕ) * g + cast (n / 9 % 3 : ℕ) * g^2 +
  cast (n / 27 % 3 : ℕ) * g^3 + cast (n / 81 % 3 : ℕ) * g^4 + cast (n / 243 % 3 : ℕ) * g^5

theorem eval_zero : eval 0 = 0 := by simp [eval]
theorem eval_one : eval 1 = 1 := by simp [eval]

theorem eval_step (i : Fin 728) : eval (step (poly i.val)) = eval (poly i.val) * g := by
  have eq : ∀ j : Fin 728, let n := poly j.val;
      step n % 3 = n / 243 % 3 ∧
      step n / 3 % 3 = (n % 3 + n / 243 % 3) % 3 ∧
      step n / 9 % 3 = n / 3 % 3 ∧
      step n / 27 % 3 = n / 9 % 3 ∧
      step n / 81 % 3 = n / 27 % 3 ∧
      step n / 243 % 3 = n / 81 % 3 := by decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := eq i
  simp only [eval, a, b, c, d, e, f, ZMod.natCast_mod, Nat.cast_add, map_add]
  simp only [add_mul, mul_assoc, ← pow_succ]
  rw [root]
  ring

theorem eval_bump (i : Fin 728) : eval (bump (poly i.val)) = eval (poly i.val) + 1 := by
  have eq : ∀ j : Fin 728, let n := poly j.val;
      bump n % 3 = (n + 1) % 3 ∧
      bump n / 3 % 3 = n / 3 % 3 ∧
      bump n / 9 % 3 = n / 9 % 3 ∧
      bump n / 27 % 3 = n / 27 % 3 ∧
      bump n / 81 % 3 = n / 81 % 3 ∧
      bump n / 243 % 3 = n / 243 % 3 := by decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := eq i
  simp only [eval, a, b, c, d, e, f, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one,
    map_add, map_one]
  ring

end ConductorDescent.Interval.Triad
