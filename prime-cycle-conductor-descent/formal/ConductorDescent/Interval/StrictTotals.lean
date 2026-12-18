module

public import Mathlib.Data.List.Basic

/-!
# Counting up to three permitted lengths

The first length receives priority if two names coincide.
In particular, a specified occurrence always gives a positive
coefficient of its length.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

variable {q r s : ℕ} {L : List ℕ}

theorem totals (allowed : ∀ p ∈ L, p = q ∨ p = r ∨ p = s) :
    ∃ i j a : ℕ, L.sum = q * i + r * j + s * a ∧ L.length = i + j + a ∧
      (q ∈ L → 0 < i) ∧ (r ∈ L → r = q ∨ 0 < j) ∧ (s ∈ L → s = q ∨ s = r ∨ 0 < a) := by
  induction L with
  | nil => exact ⟨0, 0, 0, by simp⟩
  | cons x L ih =>
    obtain ⟨i, j, a, sum, len, cq, cr, cs⟩ :=
      ih (fun y hy => allowed y (List.mem_cons_of_mem _ hy))
    have rule := allowed x (by simp)
    rw [List.sum_cons, List.length_cons]
    simp only [List.mem_cons]
    by_cases same : q = x
    · subst x
      exact ⟨i + 1, j, a, by rw [Nat.mul_succ]; omega, by omega, by omega,
        fun h => h.elim Or.inl cr, fun h => h.elim Or.inl cs⟩
    by_cases eq : r = x
    · subst x
      exact ⟨i, j + 1, a, by rw [Nat.mul_succ]; omega, by omega,
        fun h => cq (h.resolve_left same), fun _ => .inr (by omega),
        fun h => h.elim (fun e => .inr (.inl e)) cs⟩
    obtain rfl := (rule.resolve_left (Ne.symm same)).resolve_left (Ne.symm eq)
    exact ⟨i, j, a + 1, by rw [Nat.mul_succ]; omega, by omega,
      fun h => cq (h.resolve_left same), fun h => cr (h.resolve_left eq),
      fun _ => .inr (.inr (by omega))⟩

end ConductorDescent.Interval.Strict
