module

public import ConductorDescent.Interval.CubicReader
public import ConductorDescent.Interval.CubicProduct

/-!
# Linear combinations with ternary coefficients

The mask records the weights of the successive entries
of a list. The offset advances by one at each step.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine

/-- A linear combination in the field. -/
@[expose]
def mix (w : Pack) : ℕ → List F → F
  | _, [] => 0
  | i, p::l => Pack.read i w * p + mix w (i+1) l

/-- The same calculation on several columns at once. -/
@[expose]
def blend (w : Pack) : ℕ → List Pack → Pack
  | _, [] => 0
  | i, p::l =>
    let next := blend w (i+1) l
    if w.live.testBit i then
      if w.sign.testBit i then next-p else next+p
    else next

theorem Reader.blend {φ : Pack → F} (h : Reader φ) (w : Pack) (i : ℕ) (l : List Pack) :
    φ (blend w i l) = mix w i (l.map φ) := by
  induction l generalizing i with
  | nil => exact h.zero
  | cons p l ih =>
    rw [Cubic.blend,List.map_cons,mix,Pack.read]
    cases a : w.live.testBit i <;> cases b : w.sign.testBit i <;>
      simp only [Bool.false_eq_true,↓reduceIte,h.add,h.sub,ih] <;> ring

theorem mix_zero (w : Pack) (i : ℕ) (l : List F) (h : ∀ x ∈ l, x = 0) :
    mix w i l = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons p l ih =>
    rw [mix,h p (by simp),mul_zero,zero_add]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem p hx))

/-- Evaluate a linear form on the parameter vector. -/
@[expose]
def linear (w : Pack) (x : Params) : F := mix w 0 ((List.finRange 22).map x)

/-- Evaluate a linear form on a family of parameter vectors. -/
@[expose]
def parallel (w : Pack) (x : Fin 22 → Pack) : Pack := blend w 0 ((List.finRange 22).map x)

theorem Reader.parallel {φ : Pack → F} (h : Reader φ) (w : Pack) (x : Fin 22 → Pack) :
    φ (parallel w x) = linear w (fun i => φ (x i)) := by
  rw [Cubic.parallel,h.blend,List.map_map]
  rfl

theorem Degree.linear (w : Pack) : Degree 1 (linear w) := by
  have d (l : List (Fin 22)) (i : ℕ) : Degree 1 (fun x => mix w i (l.map x)) := by
    induction l generalizing i with
    | nil => exact const _ 0
    | cons j l ih =>
      simp only [List.map_cons,mix]
      exact ((coord j).scale _).add (ih _)
  exact d _ _

end ConductorDescent.Interval.Cubic
