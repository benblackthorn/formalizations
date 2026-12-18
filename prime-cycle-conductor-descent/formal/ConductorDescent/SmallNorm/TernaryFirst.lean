module

public import ConductorDescent.SmallNorm.TernaryCoordinates
import Mathlib.Order.PiLex
import Mathlib.Data.Fintype.Perm

/-!
# Choosing the first occurrence sequence

A symmetry fixing all occurrences already read cannot lower the
next index in the lexicographically first sequence. This statement
allows a different symmetry to be used at every step.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Finset

universe u

variable {G : Type u} [Group G] {A : G → ℂ} {n : ℕ} {p : Equiv.Perm (Fin 11)}

/-- No symmetry improves the next occurrence while fixing its predecessors. -/
structure First (n : ℕ) (p : Equiv.Perm (Fin 11)) : Prop where
  direct : ∀ v g, Symmetry n v g → g 0 = 0 → g 1 = 1 →
    ∀ i, (∀ j, j < i → g (p j) = p j) → p i ≤ g (p i)
  backward : ∀ v g, Symmetry n v g → g 0 = 1 → g 1 = 0 →
    ∀ i, (∀ j, j < i → g (p (reflect j)) = p j) → p i ≤ g (p (reflect i))

theorem first_position (hn : n < 60) (pos : Position A n p) :
    ∃ q, Position A n q ∧ First n q := by
  classical
  let S := univ.filter (Position A n)
  have mem (q) : q ∈ S ↔ Position A n q := by simp [S]
  let cost (q : Equiv.Perm (Fin 11)) := toLex (fun i => q i)
  obtain ⟨q, hq, le⟩ := exists_min_image S cost ⟨p, (mem p).mpr pos⟩
  have good := (mem q).mp hq
  refine ⟨q, good, ?_, ?_⟩
  · intro v g s a b i fixed
    by_contra! lower
    exact (le _ ((mem _).mpr (good.relabel hn s a b))).not_gt ⟨i, fixed, lower⟩
  intro v g s a b i fixed
  by_contra! lower
  exact (le _ ((mem _).mpr (good.reverse hn s a b))).not_gt ⟨i, fixed, lower⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
