module

public import ConductorDescent.Interval.BasisTwoRows

/-!
# Integral representations for a row with repeated labels

Beyond the three small primes, two prescribed rows leave at most four
binary expansions. If there is no common nonzero difference, the two
systems can instead be lifted independently.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {k p : ℕ} {x y : Fin 3 → Label k}

private theorem edge_cross (e f : Ends) (s : Edge) :
    Cross e f (edge (1 : Matrix Place Place ℤ) s) := by
  cases s with
  | inl i => exact Or.inl ⟨i, rfl⟩
  | inr j => exact Or.inr (Or.inl ⟨j, rfl⟩)

private theorem unit_cross (e f : Ends) (i : Place) :
    Cross e f ((1 : Matrix Place Place ℤ) i) := by
  cases i with
  | inl j => exact Or.inl ⟨_, (arrow_one Sum.inl j).symm⟩
  | inr j => exact Or.inr (Or.inl ⟨_, (arrow_one Sum.inr j).symm⟩)

theorem repeated (lo : 19 ≤ k.minFac)
    (a : ∀ i, ∃ t, p • t = x i) (b : ∀ i, ∃ t, p • t = y i)
    (dup : ¬ Function.Injective (fun i : Option (Fin 3) => i.elim 0 x)) :
    Spanned p (pair x y) := by
  by_cases sep : Separate x y
  · exact sep.span (by omega) a b
  obtain ⟨M, F, e, f, h, card, fixed⟩ := two_rows dup sep
  obtain ⟨N, D, g, sub, keep⟩ := h.finish
  have bound : N.det.natAbs ≤ 2 ^ F.card := by
    apply (crossing e f).bound
    intro i
    by_cases hi : i ∈ D
    · rw [g.free i hi]
      exact Or.inl (unit_cross _ _ _)
    by_cases hf : i ∈ F
    · obtain ⟨s, t, eq⟩ := (g.fixed i hi).1
      exact Or.inr ⟨hf, _, _, edge_cross e f s, edge_cross e f t, eq⟩
    rw [keep i hf]
    exact Or.inl (fixed i hf)
  rw [card] at bound
  refine span (fun i => eval_at i (pair x y)) (g.generate (fun _ r => r.2) ?_ ?_)
  · rintro (i | i)
    · exact a i
    exact b i
  exact (Nat.coprime_of_lt_minFac (Int.natAbs_ne_zero.mpr g.nz) (by omega)).symm

end ConductorDescent.Interval.Basis
