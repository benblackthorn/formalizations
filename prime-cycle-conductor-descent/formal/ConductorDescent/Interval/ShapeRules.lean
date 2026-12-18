module

public import ConductorDescent.Interval.ShapeReduction
public import ConductorDescent.Interval.LabelsChain
public import ConductorDescent.Interval.LabelsDouble

/-!
# Constraints on a putative failure of lifting

Keep the two rows ordered. The single-incidence test applies to every
prime. The additional tests are needed only at the smallest primes.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p q : ℕ} {a b : Fin 3 → Label k} {f g : Place → Label k}

/-- Directed incidence restrictions with the first row distinguished. -/
structure Rules (q : ℕ) (a b : Fin 3 → Label k) : Prop where
  single : ∀ i j, ¬ Isolated a b i j
  chain : q ≤ 17 → ∀ i j t, ¬ Chain a b i j t
  double : q = 11 → ∀ i j u v, ¬ Double a b i j u v

/-- Data in force after the determinant reduction. -/
structure Failure (p q : ℕ) (a b : Fin 3 → Label k) : Prop where
  paired : Paired (pair a b)
  lift : ∀ i, ∃ t, p • t = pair a b i
  killed : ∀ i, q • pair a b i = 0
  left : Rules q a b
  right : Rules q b a
  bad : ¬ Spanned p (pair a b)

theorem Paired.move (h : Paired f) (σ : Equiv.Perm Place) (eq : ∀ i, Same (g i) (f (σ i))) :
    Paired g := by
  intro i
  refine ⟨(eq i).symm.nz (h (σ i)).1, ?_⟩
  rw [← (h (σ i)).2]
  apply card_bij (fun j _ => σ j)
  · intro j hj
    exact mem_places.mpr (((eq j).symm.trans (mem_places.mp hj)).trans (eq i))
  · exact fun _ _ _ _ e => σ.injective e
  intro j hj
  obtain ⟨t, rfl⟩ := σ.surjective j
  exact ⟨t, mem_places.mpr (((eq t).trans (mem_places.mp hj)).trans (eq i).symm), rfl⟩

theorem swapped (h : Spanned p (pair b a)) : Spanned p (pair a b) := by
  obtain ⟨I, _, v, c, ok, eq⟩ := h
  refine ⟨I, inferInstance, fun i => v i ∘ Sum.swap, c, fun i s t e => ?_, fun j => ?_⟩
  · apply (show edge (v i ∘ Sum.swap) s = edge (v i) (Sum.swap s) by cases s <;> rfl).trans
    refine (ok i (Sum.swap s) (Sum.swap t) ?_).trans (by cases t <;> rfl)
    cases s <;> cases t <;> exact e
  exact (eq (Sum.swap j)).trans (by cases j <;> rfl)

theorem Failure.swap (h : Failure p q a b) : Failure p q b a := by
  refine ⟨h.paired.move (Equiv.sumComm _ _) ?_, ?_, ?_, h.right, h.left,
    fun e => h.bad (swapped e)⟩
  · rintro (i | i) <;> exact Or.inl rfl
  · rintro (i | i)
    · exact h.lift (.inr i)
    exact h.lift (.inl i)
  rintro (i | i)
  · exact h.killed (.inr i)
  exact h.killed (.inl i)

end ConductorDescent.Interval.Shape
