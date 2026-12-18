module

public import ConductorDescent.Interval.LabelsSelectors

/-!
# The two shapes of a nonconstant triangle

Up to sign, either the three edges are all distinct or a single
edge magnitude controls the two-colour equation. In the latter
case it suffices to give colour zero to twice that magnitude.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {E : Type} [AddCommGroup E] {x y : E}
  {a b : Fin 2 → E} {f : E → ZMod 2}

/-- The two differences are distinct even after reversing orientation. -/
@[expose]
def Separate (x y : E) : Prop := x ≠ y ∧ x ≠ -y

/-- All three edges are nonzero and have distinct magnitudes up to sign. -/
@[expose]
def Simple (a : Fin 2 → E) : Prop :=
  a 0 ≠ 0 ∧ a 1 ≠ 0 ∧ a 0 - a 1 ≠ 0 ∧
  Separate (a 0) (a 1) ∧ Separate (a 0 - a 1) (a 0) ∧ Separate (a 0 - a 1) (a 1)

/-- The step ±x ≠ 0 occurs at the mark and every symmetric test vanishing at 2x fits. -/
@[expose]
def Step (a : Fin 2 → E) (x : E) : Prop :=
  x ≠ 0 ∧ Active a (pick x) ∧ ∀ f, Symmetric f → f (x + x) = 0 → Triangle a f

theorem Separate.flip (h : Separate x y) : Separate y x :=
  ⟨h.1.symm, fun eq => h.2 (by rw [eq, neg_neg])⟩

theorem Separate.off (h : Separate x y) : pick x y = 0 := by
  simp [pick, h.flip.1, h.flip.2]

theorem simple_cut (s : Simple a) (b : Fin 2 → E) :
    ∃ w, Accepts a w ∧ Accepts b w ∧ Active a w := by
  obtain ⟨l, r, d, q, m, n⟩ := s
  apply joint ((pick_symmetric l).join (pick_symmetric d))
    ((pick_symmetric r).join (pick_symmetric d)) _ _ _ _ _ b
  all_goals
    simp only [Triangle, Pi.add_apply, q.off, q.flip.off, m.off, m.flip.off, n.off,
      n.flip.off]
    simp [pick, ZMod.neg_eq_self_mod_two]

theorem automatic (s : Symmetric f) (h : a 0 = 0 ∨ a 1 = 0 ∨ a 0 = a 1) :
    Triangle a f := by
  rcases h with l | r | e <;>
    simp [Triangle, *, s.1, s.2, ZMod.neg_eq_self_mod_two]

theorem irregular (l : a 0 ≠ 0) (r : a 1 ≠ 0) (d : a 0 - a 1 ≠ 0)
    (no : ¬ Simple a) :
    a 0 = -a 1 ∨ a 0 + a 0 = a 1 ∨ a 1 + a 1 = a 0 := by
  by_contra! h
  apply no
  refine ⟨l, r, d, ⟨sub_ne_zero.mp d, h.1⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun eq => r (add_left_cancel (by simpa using (sub_eq_iff_eq_add.mp eq).symm :
      a 0 + a 1 = a 0 + 0))
  · intro eq
    apply h.2.1
    calc
      _ = a 0 + (-a 0 + a 1) := congrArg (a 0 + ·) (sub_eq_iff_eq_add.mp eq)
      _ = _ := add_neg_cancel_left _ _
  · exact fun eq => h.2.2 (sub_eq_iff_eq_add.mp eq).symm
  · exact fun eq => l (by rw [sub_eq_iff_eq_add.mp eq, neg_add_cancel])

theorem stepped (nz : ∃ i, a i ≠ 0) (no : ¬ Simple a) : ∃ x, Step a x := by
  by_cases h : a 0 = 0 ∨ a 1 = 0 ∨ a 0 = a 1
  · obtain ⟨i, hi⟩ := nz
    exact ⟨a i, hi, ⟨i, by simp [pick]⟩, fun _ s _ => automatic s h⟩
  push Not at h
  obtain ⟨l, r, d⟩ := h
  rcases irregular l r (sub_ne_zero.mpr d) no with eq | eq | eq
  · refine ⟨a 1, r, ⟨1, by simp [pick]⟩, fun f s z => ?_⟩
    simp only [Triangle, eq, sub_eq_add_neg, ← neg_add, s.2, z, add_neg_cancel]
  · refine ⟨a 0, l, ⟨0, by simp [pick]⟩, fun f s z => ?_⟩
    rw [Triangle, ← eq, sub_add_cancel_left, s.2, z, sub_zero]
  refine ⟨a 1, r, ⟨1, by simp [pick]⟩, fun f s z => ?_⟩
  rw [Triangle, ← eq, add_sub_cancel_right, z, zero_sub, ZMod.neg_eq_self_mod_two]

end ConductorDescent.Interval.Labels
