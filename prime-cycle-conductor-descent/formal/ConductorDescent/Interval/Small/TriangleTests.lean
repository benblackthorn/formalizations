module

public import ConductorDescent.Interval.LabelsThree
public import ConductorDescent.Interval.LoneMark

/-!
# Selecting one edge magnitude on two triangles
-/

public section

namespace ConductorDescent.Interval.Small.Signs

open Boundary Finset Labels
open scoped Classical

universe u

variable {k : ℕ} {a b : Fin 2 → Label k} {x : Label k} {f : Label k → ZMod 2}

/-- No nontrivial two-colouring works on both triangles. -/
@[expose]
def Locked (a b : Fin 2 → Label k) : Prop :=
  ∀ f, Accepts a f → Accepts b f → Active a f ∨ Active b f → False

theorem Locked.flip (h : Locked a b) : Locked b a :=
  fun f l r u => h f r l u.symm

theorem Locked.pick_edge (h : Locked a b) (lo : 5 ≤ k.minFac) (nz : ∃ i, a i ≠ 0) :
    ∃ x, x ≠ 0 ∧ Active a (pick x) ∧ Triangle a (pick x) ∧ ¬ Triangle b (pick x) := by
  have no : ¬ Simple a := by
    intro s
    obtain ⟨w, l, r, u⟩ := simple_cut s b
    exact h w l r (.inl u)
  obtain ⟨x, nx, u, v⟩ := stepped nz no
  have s := pick_symmetric nx
  have t := v (pick x) s (shorter lo nx).off
  exact ⟨x, nx, u, t, fun m => h _ (accepts s t) (accepts s m) (.inl u)⟩

theorem rigid (s : Labels.Symmetric f) (h : ¬ Triangle a f) :
    Function.Injective (fun i : Option (Fin 2) => i.elim 0 a) := by
  have left : a 0 ≠ 0 := fun e => h (automatic s (.inl e))
  have right : a 1 ≠ 0 := fun e => h (automatic s (.inr (.inl e)))
  have diff : a 0 ≠ a 1 := fun e => h (automatic s (.inr (.inr e)))
  intro i j
  fin_cases i <;> fin_cases j <;> simp [left, right, diff, left.symm, right.symm, diff.symm]

theorem not_opposite (lo : 5 ≤ k.minFac) (nz : x ≠ 0) : x ≠ -x := by
  intro e
  exact nz (small_multiple (m := 2) (by decide) (by omega) (by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e))

theorem not_all (lo : 5 ≤ k.minFac) (nx : x ≠ 0) (a : Fin 2 → Label k) :
    ¬ (pick x (a 0) = 1 ∧ pick x (a 1) = 1 ∧ pick x (a 0 - a 1) = 1) := by
  have s := pick_symmetric nx
  have off := (shorter lo nx).off
  rintro ⟨l, r, t⟩
  have seen {y : Label k} (p : pick x y = 1) : y = x ∨ y = -x := by
    by_contra h
    simp [pick, h] at p
  rcases seen l with hl | hl <;> rcases seen r with hr | hr <;>
    simp only [hl, hr, sub_self, sub_eq_add_neg, neg_neg, ← neg_add, s.1, s.2, off] at t <;>
    exact zero_ne_one t

private theorem lone_of_test (lo : 5 ≤ k.minFac) (s : Labels.Symmetric f)
    (da : Function.Injective (fun i : Option (Fin 2) => i.elim 0 a))
    {i : Fin 2} (unique : ∀ j, f (a j) = f (a i) → j = i) (other : ∀ j, f (b j) ≠ f (a i)) :
    LoneMark a b i := by
  have nz : a i ≠ 0 := by
    intro e
    have h : some i = none := da e
    contradiction
  refine ⟨nz, fun j e => unique j (congrArg f e), ?_, fun j e => other j (congrArg f e), ?_⟩
  · intro j e
    have eq := unique j ((congrArg f e).trans (s.2 _))
    exact not_opposite lo nz (eq ▸ e)
  exact fun j e => other j ((congrArg f e).trans (s.2 _))

theorem twin (lo : 5 ≤ k.minFac) (s : Labels.Symmetric f)
    (da : Function.Injective (fun i : Option (Fin 2) => i.elim 0 a))
    (no : ∀ i, ¬ LoneMark a b i)
    (eq : f (b 0) = f (b 1)) : f (a 0) = f (a 1) := by
  by_contra diff
  by_cases u : f (b 0) = f (a 0)
  · refine no 1 (lone_of_test lo s da ?_ ?_)
    · intro j; fin_cases j <;> simp [diff]
    intro j
    fin_cases j <;> simp [← eq, u, diff]
  refine no 0 (lone_of_test lo s da ?_ ?_)
  · intro j; fin_cases j <;> simp [Ne.symm diff]
  intro j
  fin_cases j <;> simp [← eq, u]

end ConductorDescent.Interval.Small.Signs
