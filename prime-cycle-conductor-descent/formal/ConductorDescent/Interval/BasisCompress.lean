module

public import ConductorDescent.Interval.BasisDeterminant

/-!
# Compressing repeated magnitudes

A coordinate is either zero or a signed representative. Two nonzero
representatives always lift. In three dimensions failure forces a
full comparison frame, with no coordinates left free.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {k p : ℕ} {I : Type} [Fintype I] [DecidableEq I] {f : Place → Label k}

/-- A cover of all six slot labels by signed copies of the representatives. -/
@[expose]
def Cover (x : I → Label k) (f : Place → Label k) : Prop :=
  ∀ i, f i = 0 ∨ ∃ j, f i = x j ∨ f i = -x j

theorem Cover.forms {x : I → Label k} (h : Cover x f) :
    ∃ a : Place → Row I, (∀ i, weight (a i) ≤ 1) ∧ ∀ i, eval (a i) x = f i := by
  have each (i : Place) : ∃ r : Row I, weight r ≤ 1 ∧ eval r x = f i := by
    rcases h i with zero | ⟨j, eq | neg⟩
    · exact ⟨0, by simp [weight], (eval_zero _).trans zero.symm⟩
    · exact ⟨_, (weight_unit j).le, (eval_at j x).trans eq.symm⟩
    refine ⟨(-1 : ℤ) • (1 : Matrix I I ℤ) j, ?_, ?_⟩
    · simpa [weight] using (weight_unit j).le
    rw [eval_smul, eval_at, neg_one_smul, neg]
  choose a small eq using each
  exact ⟨a, small, eq⟩

theorem Cover.two {x : Fin 2 → Label k} (h : Cover x f)
    (lo : 11 ≤ k.minFac) (nz : ∀ i, x i ≠ 0)
    (lift : ∀ i, ∃ t, p • t = x i) : Spanned p f := by
  obtain ⟨a, small, eq⟩ := h.forms
  obtain ⟨M, F, g, _⟩ := (Frame.start (Comparison a x)).finish
  have bound := square (g.bounded small (by omega) nz)
  exact span eq (g.generate (fun _ r => r.2) lift
    (Nat.coprime_of_lt_minFac (Int.natAbs_ne_zero.mpr g.nz) (by omega)).symm)

theorem Cover.obstruction {x : Fin 3 → Label k} (h : Cover x f)
    (lo : 11 ≤ k.minFac) (nz : ∀ i, x i ≠ 0)
    (lift : ∀ i, ∃ t, p • t = x i) (bad : ¬ Spanned p f) :
    ∃ d, 0 < d ∧ d ≤ 31 ∧ ¬ Nat.Coprime d k ∧ ∀ i, d • x i = 0 := by
  obtain ⟨a, small, eq⟩ := h.forms
  obtain ⟨M, F, g, _⟩ := (Frame.start (Comparison a x)).finish
  have rows := g.bounded small (by omega) nz
  have notcop : ¬ M.det.natAbs.Coprime k := fun cop =>
    bad (span eq (g.generate (fun _ r => r.2) lift cop))
  have pos := Int.natAbs_pos.mpr g.nz
  have empty : F = ∅ := by
    by_contra ne
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp ne
    have bound := flat rows (i := i) (by rw [g.free _ hi, unit_size])
    exact notcop (Nat.coprime_of_lt_minFac pos.ne' (by omega)).symm
  subst F
  exact ⟨_, pos, cube rows, notcop, fun i => int_hit (g.killed (fun _ r => r.2) i)⟩

end ConductorDescent.Interval.Basis
