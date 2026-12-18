module

public import ConductorDescent.Interval.BasisArrows
import ConductorDescent.Interval.BasisBinary

/-!
# The comparison system of one row

Three free coordinates cost at most eight in the determinant.
This suffices when the rows have no common nonzero difference.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {k p : ℕ} {x : Fin 3 → Label k}

private theorem transfer : Transfer (fun r => ∃ e, r = arrow id e) := by
  intro q x nx
  obtain ⟨g, hg, nz⟩ := distinguish nx
  refine ⟨g ∘ x, nz, ?_⟩
  rintro _ ⟨e, rfl⟩
  exact arrow_map _ _ _ g hg _ (fun _ => rfl)

/-- Equations comparing two directed differences from a single row. -/
@[expose]
def Block (x : Fin 3 → Label k) (r : Row (Fin 3)) : Prop :=
  (∃ s t, r = arrow id s - arrow id t) ∧ eval r x = 0

theorem single (lo : 11 ≤ k.minFac) (lift : ∀ i, ∃ y, p • y = x i) :
    Generated p (Block x) x := by
  obtain ⟨M, F, h, _⟩ := (Frame.start (Block x)).finish
  have small : M.det.natAbs ≤ 8 := by
    refine transfer.bound M univ (fun i => ?_)
    by_cases hi : i ∈ F
    · exact Or.inl ⟨(some i, none), (h.free i hi).trans (arrow_one id _).symm⟩
    obtain ⟨s, t, eq⟩ := (h.fixed i hi).1
    exact Or.inr ⟨mem_univ _, _, _, ⟨s, rfl⟩, ⟨t, rfl⟩, eq⟩
  exact h.generate (fun _ e => e.2) lift
    (Nat.coprime_of_lt_minFac (Int.natAbs_ne_zero.mpr h.nz) (by omega)).symm

theorem respects {v : Fin 3 → ℤ} (ok : ∀ r, Block x r → eval r v = 0)
    (e f : Ends) (h : gap x e.1 e.2 = gap x f.1 f.2) :
    gap v e.1 e.2 = gap v f.1 f.2 := by
  have eq := ok _ ⟨⟨e, f, rfl⟩, by rw [eval_sub, arrow_eval, arrow_eval]; exact sub_eq_zero.mpr h⟩
  rw [eval_sub, arrow_eval, arrow_eval] at eq
  exact sub_eq_zero.mp eq

theorem zero_gap {v : Fin 3 → ℤ} (ok : ∀ r, Block x r → eval r v = 0)
    (e : Ends) (h : gap x e.1 e.2 = 0) : gap v e.1 e.2 = 0 := by
  exact (respects ok e (none, none) (h.trans (sub_self 0).symm)).trans (sub_self _)

end ConductorDescent.Interval.Basis
