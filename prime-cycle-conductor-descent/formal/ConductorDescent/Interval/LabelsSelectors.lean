module

public import ConductorDescent.Interval.LabelsCut

/-!
# Two-colour tests on a triangle

There is just one compatibility equation to check on three slots.
If its three nonzero edge magnitudes are distinct, two independent
tests satisfy that equation. At least one nonzero combination then
satisfies the other row as well.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {E : Type} [AddCommGroup E] {x y : E}
  {a b : Fin 2 → E} {f g : E → ZMod 2}

/-- The test vanishes at zero and ignores the orientation of a difference. -/
@[expose]
def Symmetric (f : E → ZMod 2) : Prop :=
  f 0 = 0 ∧ ∀ x, f (-x) = f x

/-- The third edge’s colour equals the difference of the two colours at the mark. -/
@[expose]
def Triangle (a : Fin 2 → E) (f : E → ZMod 2) : Prop :=
  f (a 0 - a 1) = f (a 0) - f (a 1)

/-- Some unmarked slot has nonzero colour. -/
@[expose]
def Active (a : Fin 2 → E) (f : E → ZMod 2) : Prop := ∃ i, f (a i) ≠ 0

theorem accepts (s : Symmetric f) (t : Triangle a f) : Accepts a f := by
  have rev : f (a 1 - a 0) = f (a 1) - f (a 0) := by
    rw [← neg_sub, s.2, t, ← neg_sub (f (a 1)), ZMod.neg_eq_self_mod_two]
  unfold Triangle at t
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [gap, s.1, s.2, t, rev, ZMod.neg_eq_self_mod_two]

/-- Select one magnitude, ignoring orientation. -/
@[expose]
noncomputable def pick (x y : E) : ZMod 2 := if y = x ∨ y = -x then 1 else 0

theorem pick_symmetric (h : x ≠ 0) : Symmetric (pick x) := by
  refine ⟨by simp [pick, h.symm, h], fun z => ?_⟩
  simp [pick, neg_eq_iff_eq_neg, or_comm]

theorem Symmetric.join (s : Symmetric f) (r : Symmetric g) : Symmetric (f + g) :=
  ⟨by simp [s.1, r.1], fun z => by simp [s.2, r.2]⟩

theorem joint (u : Symmetric f) (v : Symmetric g)
    (l : f (a 0) = 1) (r : g (a 1) = 1) (n : g (a 0) = 0)
    (h : Triangle a f) (k : Triangle a g) (b : Fin 2 → E) :
    ∃ w, Accepts a w ∧ Accepts b w ∧ Active a w := by
  by_cases j : Triangle b f
  · exact ⟨f, accepts u h, accepts u j, 0, by simp [l]⟩
  by_cases o : Triangle b g
  · exact ⟨g, accepts v k, accepts v o, 1, by simp [r]⟩
  have both : Triangle a (f + g) := by
    unfold Triangle at h k
    simp only [Triangle, Pi.add_apply, h, k]
    abel
  have change {z : E → ZMod 2} (bad : ¬ Triangle b z) :
      z (b 0 - b 1) = z (b 0) - z (b 1) + 1 := by
    have test : ∀ x y : ZMod 2, x ≠ y → x = y + 1 := by decide
    exact test _ _ bad
  refine ⟨f + g, accepts (u.join v) both, accepts (u.join v) ?_, 0, by simp [l, n]⟩
  have zero : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [Triangle, Pi.add_apply, change j, change o]
  rw [add_add_add_comm, zero, add_zero]
  abel

end ConductorDescent.Interval.Labels
