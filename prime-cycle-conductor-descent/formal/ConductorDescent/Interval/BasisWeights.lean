module

public import ConductorDescent.Interval.BasisCompare

/-!
# Weights of compressed comparison rows

Replacing all labels by signed copies of a few representatives gives
comparison rows of weight at most four. Coordinates of absolute value
four would force a nonzero representative to vanish.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

/-- Sum of the absolute coefficients. -/
@[expose]
def weight (r : Row I) := ∑ i, (r i).natAbs

omit [DecidableEq I] in
theorem weight_sub (r s : Row I) : weight (r - s) ≤ weight r + weight s := by
  unfold weight
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => Int.natAbs_sub_le _ _

theorem weight_unit (i : I) : weight ((1 : Matrix I I ℤ) i) = 1 := by
  simp [weight, Matrix.one_apply, apply_ite Int.natAbs]

omit [DecidableEq I] in
private theorem gap_bound {a : Fin 3 → Row I} (small : ∀ i, weight (a i) ≤ 1)
    (i j : Option (Fin 3)) : weight (gap a i j) ≤ 2 := by
  have b (s : Option (Fin 3)) : weight (s.elim 0 a) ≤ 1 := by
    cases s with
    | none => simp [weight]
    | some t => exact small t
  exact (weight_sub _ _).trans (Nat.add_le_add (b i) (b j))

omit [DecidableEq I] in
theorem Comparison.short {a : Place → Row I} {x : I → Label k} {r : Row I}
    (h : Comparison a x r) (small : ∀ i, weight (a i) ≤ 1) : weight r ≤ 4 := by
  have b (s : Edge) : weight (edge a s) ≤ 2 := by
    rcases s with s | s
    · exact gap_bound (a := a ∘ Sum.inl) (fun i => small _) s.1 s.2
    exact gap_bound (a := a ∘ Sum.inr) (fun i => small _) s.1 s.2
  obtain ⟨s, t, rfl⟩ := h.1
  exact (weight_sub _ _).trans (Nat.add_le_add (b s) (b t))

theorem unit_eval_sum (r : Row I) (i : I) (x : I → Label k)
    (w : weight r ≤ 4) (big : 4 ≤ (r i).natAbs) : eval r x = r i • x i := by
  apply sum_eq_single_of_mem i (mem_univ _)
  intro j _ ne
  have h : (r i).natAbs + (r j).natAbs ≤ weight r := by
    simpa [ne.symm, weight] using sum_le_sum_of_subset (f := fun z => (r z).natAbs)
      (subset_univ ({i, j} : Finset I))
  rw [show r j = 0 by omega, zero_smul]

theorem int_hit {n : ℤ} {x : Label k} (h : n • x = 0) : n.natAbs • x = 0 := by
  rw [← natCast_zsmul, Int.natCast_natAbs]
  rcases le_total 0 n with pos | neg
  · rwa [abs_of_nonneg pos]
  rwa [abs_of_nonpos neg, neg_smul, neg_eq_zero]

theorem Comparison.bounded {a : Place → Row I} {x : I → Label k} {r : Row I}
    (h : Comparison a x r) (small : ∀ i, weight (a i) ≤ 1)
    (lo : 7 ≤ k.minFac) (nz : ∀ i, x i ≠ 0) (i : I) : (r i).natAbs ≤ 3 := by
  by_contra! big
  have w := h.short small
  have low : (r i).natAbs ≤ weight r := single_le_sum (f := fun j => (r j).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  have ok := h.2
  rw [unit_eval_sum _ i _ w big] at ok
  exact nz i (small_multiple (by omega) (by omega) (int_hit ok))

end ConductorDescent.Interval.Basis
