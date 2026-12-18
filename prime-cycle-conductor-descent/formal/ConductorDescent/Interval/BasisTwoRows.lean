module

public import ConductorDescent.Interval.BasisCrossing
public import ConductorDescent.Interval.BasisSeparate
import ConductorDescent.Interval.BasisInsert

/-!
# Starting from two prescribed rows

A duplicate slot label gives a single vanishing incidence. Any common
nonzero difference gives an independent second row, since its right
edge is not a loop.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {k : ℕ} {x y : Fin 3 → Label k}

private theorem split_edge {e : Ends} (ne : e.1 ≠ e.2) :
    ∃ z : Fin 3 → ℤ, gap z e.1 e.2 ≠ 0 := by
  rcases e with ⟨_ | i, _ | j⟩
  · exact (ne rfl).elim
  · exact ⟨fun _ => 1, by simp [gap]⟩
  · exact ⟨fun _ => 1, by simp [gap]⟩
  have ij : i ≠ j := fun eq => ne (congrArg some eq)
  exact ⟨fun a => if a = i then 1 else 0, by simp [gap, ij.symm]⟩

private theorem left {d : Ends} (hd : gap x d.1 d.2 = 0) :
    Comparison (1 : Matrix Place Place ℤ) (pair x y) (arrow Sum.inl d) := by
  refine ⟨⟨Sum.inl d, Sum.inl (none, none), ?_⟩, ?_⟩
  · change _ = arrow (I := Place) Sum.inl d - (0 - 0)
    rw [sub_zero, sub_zero]
  rw [arrow_eval]
  exact hd

private theorem bridge {e f : Ends} (same : gap x e.1 e.2 = gap y f.1 f.2) :
    Comparison (1 : Matrix Place Place ℤ) (pair x y) (arrow Sum.inl e - arrow Sum.inr f) := by
  refine ⟨⟨Sum.inl e, Sum.inr f, rfl⟩, ?_⟩
  rw [eval_sub, arrow_eval, arrow_eval]
  exact sub_eq_zero.mpr same

theorem two_rows (dup : ¬ Function.Injective (fun i : Option (Fin 3) => i.elim 0 x))
    (cross : ¬ Separate x y) :
    ∃ M F e f, Frame (Comparison (1 : Matrix Place Place ℤ) (pair x y)) M F ∧
      F.card = 4 ∧
      ∀ i ∉ F, Cross e f (M i) := by
  unfold Function.Injective at dup
  unfold Separate at cross
  push Not at dup cross
  obtain ⟨a, b, eq, ne⟩ := dup
  obtain ⟨e, f, same, nz⟩ := cross
  let d : Ends := (a, b)
  obtain ⟨z, hz⟩ := split_edge (e := d) ne
  have nf : f.1 ≠ f.2 := by
    intro bad
    exact nz (same.trans (by rw [gap, bad, sub_self]))
  obtain ⟨w, hw⟩ := split_edge nf
  obtain ⟨i, hi, h⟩ := (Frame.start (Comparison (1 : Matrix Place Place ℤ) (pair x y))).insert
    (left (d := d) (sub_eq_zero.mpr eq)) (pair z 0)
    (fun j bad => (bad (mem_univ j)).elim) (by rw [arrow_eval]; exact hz)
  obtain ⟨j, hj, g⟩ := h.insert (bridge same) (pair 0 w)
    (fun l hl => by
      have li : l = i := by simpa using hl
      rw [li, updateRow_self, arrow_eval]
      change gap 0 a b = (0 : ℤ)
      cases a <;> cases b <;> simp [gap]) (by
        rw [eval_sub, arrow_eval, arrow_eval]
        change gap 0 e.1 e.2 - gap w f.1 f.2 ≠ 0
        have : gap 0 e.1 e.2 = (0 : ℤ) := by cases e.1 <;> cases e.2 <;> simp [gap]
        rw [this, zero_sub]
        exact neg_ne_zero.mpr hw)
  refine ⟨_, _, e, f, g, ?_, fun t ht => ?_⟩
  · rw [card_erase_of_mem hj, card_erase_of_mem hi]
    decide
  by_cases tj : t = j
  · rw [tj, updateRow_self]
    exact Or.inr (Or.inr rfl)
  have ti : t = i := by simpa [tj] using ht
  rw [updateRow_ne tj, ti, updateRow_self]
  exact Or.inl ⟨d, rfl⟩

end ConductorDescent.Interval.Basis
