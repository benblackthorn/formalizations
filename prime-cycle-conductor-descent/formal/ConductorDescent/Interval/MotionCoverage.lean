module

public import ConductorDescent.Interval.MotionOne
public import ConductorDescent.Statements.Families

/-!
# Coverage when the original labels have an integral representation

Return the pair to the prime alphabet. Every component of the
representation then gives a comparison vector. They are multiples
of one successful direction, so the removed rotations are powers
of a common parameter.
-/

public section

namespace ConductorDescent.Interval.Motion

universe u v

open Boundary Finset Labels
open scoped Classical

variable {k p j : ℕ} {G : Type u} [Group G] [Fintype G] {W V : G → ℂ}

private theorem parameter {u : Place → Label k} {z : Place → ℤ} {i : Place}
    (h : ∀ j, u j = z j • u i) (f : Fin 3 → Place) (a : Option (Fin 3)) :
    value (a.elim 0 (u ∘ f)) = value (u i) ^ a.elim 0 (z ∘ f) := by
  cases a with
  | none => exact value_zero.trans (zpow_zero _).symm
  | some t => exact (congrArg value (h (f t))).trans (value_zpow _ _)

/-- A nontrivial combination of integer comparison vectors gives a
point on one of the stated circles. -/
theorem covered (A : Marked k p (Fin 3) W) (B : Marked k p (Fin 3) V)
    (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (l : IsRow k W) (r : IsRow k V)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j p (correctedList W V t))
    (outside : ∃ i, pair A.code B.code i ≠ 0)
    (span : Spanned p (pair A.code B.code)) :
    ∃ C ∈ circles p G, (W, V) ∈ C := by
  obtain ⟨I, _, v, c, ok, eq⟩ := span
  let u := fun j => ∑ i, v i j • c i
  obtain ⟨S, T, s, a, b⟩ := starting A B pp.one_lt l r cyc (combine ok c) eq
  obtain ⟨i, ni⟩ := outside
  have active : ∃ t, v t i ≠ 0 := by
    by_contra! zero
    exact ni (by rw [← eq]; simp [zero])
  obtain ⟨t, ht⟩ := active
  obtain ⟨z, good, m, one⟩ := direction _ (ok t) ht s pp lo n ft
  have power (j) : u j = z j • u m :=
    ratio v c (fun a => proportional s pp lo n ft good one j (ok a))
  have hit := successful s pp lo n ft good one
  have norm : ‖value (u m)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (root_value _) A.hk
  refine ⟨_, ⟨_, hit, rfl⟩, value (u m), norm, Prod.ext (funext ?_) (funext ?_)⟩
  · intro x
    exact ((a x).trans (congrArg (S.letter x * ·) (parameter power Sum.inl _))).symm
  intro x
  exact ((b x).trans (congrArg (T.letter x * ·) (parameter power Sum.inr _))).symm

end ConductorDescent.Interval.Motion
