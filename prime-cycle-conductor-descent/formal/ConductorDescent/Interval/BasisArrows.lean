module

public import ConductorDescent.Interval.BasisCompare

/-!
# Incidence rows

A single directed edge compares two slot labels, one of which may be
the fixed mark. Its vanishing survives any map fixing zero.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {E : Type} [AddCommGroup E]

/-- Incidence row for an edge, with an optional zero endpoint. -/
@[expose]
def arrow (f : Fin 3 → I) (e : Ends) : Row I :=
  gap ((1 : Matrix I I ℤ) ∘ f) e.1 e.2

theorem arrow_eval (f : Fin 3 → I) (e : Ends) (x : I → E) :
    eval (arrow f e) x = gap (x ∘ f) e.1 e.2 := by
  rw [arrow, eval_gap]
  exact congrArg (fun z => gap z e.1 e.2) (funext fun i => eval_at (f i) x)

omit [Fintype I] in
theorem arrow_one (f : Fin 3 → I) (i : Fin 3) :
    arrow f (some i, none) = (1 : Matrix I I ℤ) (f i) := by
  exact sub_zero _

omit [Fintype I] [DecidableEq I] in
theorem gap_map (f : Fin 3 → I) (e : Ends) (x : I → E) (g : E → ℤ) (h : g 0 = 0)
    (y : I → ℤ) (eq : ∀ i, y (f i) = g (x (f i))) :
    gap (y ∘ f) e.1 e.2 =
      g (e.1.elim 0 (x ∘ f)) - g (e.2.elim 0 (x ∘ f)) := by
  rcases e with ⟨_ | i, _ | j⟩ <;> simp [gap, h, eq]

theorem arrow_map (f : Fin 3 → I) (e : Ends) (x : I → E) (g : E → ℤ) (h : g 0 = 0)
    (y : I → ℤ) (eq : ∀ i, y (f i) = g (x (f i))) (z : eval (arrow f e) x = 0) :
    eval (arrow f e) y = 0 := by
  rw [arrow_eval, gap, sub_eq_zero] at z
  rw [arrow_eval, gap_map f e x g h y eq, z, sub_self]

omit [Fintype I] [DecidableEq I] in
theorem distinguish {x : I → E} (nx : x ≠ 0) :
    ∃ g : E → ℤ, g 0 = 0 ∧ g ∘ x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nx
  change x i ≠ 0 at hi
  refine ⟨fun a => if a = 0 then 0 else 1, by simp, ?_⟩
  intro bad
  have := congrFun bad i
  simp [hi] at this

end ConductorDescent.Interval.Basis
