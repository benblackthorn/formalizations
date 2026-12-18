module

public import ConductorDescent.Interval.CubicBounds

/-!
# Linear combinations with linear multipliers

Each multiplier is a linear form in the free parameters.
Such a combination of the second moment equations has
degree at most three, and vanishes on every solution.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine Lift

variable (n : Spot → ℕ) (p : Plan) (ws : List Pack)

/-- Multiply each quadratic by the corresponding linear form and sum. -/
@[expose]
def combine (x : Params) : F :=
  ((queries.zip ws).map fun t => linear t.2 x * equation n (p.plug x) true t.1).sum

/-- Evaluate the combination at all encoded assignments. -/
@[expose]
def together (x : Fin 22 → Pack) : Pack :=
  ((queries.zip ws).map fun t => parallel t.2 x * columns n (p.batch x) true t.1).sum

theorem deg_combine : Degree 3 (combine n p ws) := by
  apply Degree.sum (queries.zip ws)
    (fun t x => linear t.2 x * equation n (p.plug x) true t.1)
  exact fun t => (Degree.linear t.2).mul (deg_equation p n t.1)

theorem combine_zero (x : Params) (h : Valid n (p.plug x)) : combine n p ws x = 0 := by
  simp only [combine,h true,mul_zero,List.sum_map_zero]

theorem together_read (x : Fin 22 → Pack) (i : ℕ) :
    Pack.read i (together n p ws x) = combine n p ws (Pack.read i ∘ x) := by
  have h := Pack.reader i
  rw [together,h.sum,List.map_map,combine]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_apply]
  rw [Pack.read_mul,h.parallel,h.columns (fun _ => Pack.read_mul i),p.batch_read x h]
  rfl

end ConductorDescent.Interval.Cubic
