module

public import ConductorDescent.Interval.LiftData

/-!
# First and second moment equations for a lift

At a pair of spots the high digit of the difference is
u − v plus the carry correction. Expanding its square
uses only the first two moments at the two spots.
-/

public section

namespace ConductorDescent.Interval.Lift

universe u v

open Nine Finset

/-- First or second power of the digit. -/
@[expose]
def weight (sq : Bool) (u : F) : F := if sq then u^2 else u

/-- First and second moment of a directed difference. -/
@[expose]
def rectangle (sq : Bool) (a b d x y z w : F) : F :=
  let t := x*b - a*y
  if sq then z*b + a*w + x*y - d*t + d^2*a*b else t + d*a*b

/-- Contribution from one starting spot to the chosen equation. -/
@[expose]
def term (n : Spot → ℕ) (v : Key → F) (sq : Bool) (q : Query) (s : Spot) : F :=
  match q with
  | .inl (b,x) =>
    if s.side = b ∧ s.time = x then
      if sq then Y n v s else X n v s
    else 0
  | .inr (r,up,c) =>
    if up && !s.upper then 0 else
    let t := target s r up c
    rectangle sq (n s) (n t) (debt (v none) s.time t.time)
      (X n v s) (X n v t) (Y n v s) (Y n v t)

/-- The sum over the spots must vanish in the prime field. -/
@[expose]
def equation (n : Spot → ℕ) (v : Key → F) (sq : Bool) (q : Query) : F :=
  (spots.map (term n v sq q)).sum

/-- Both moments vanish for all directed differences and whole fibres. -/
@[expose]
def Valid (n : Spot → ℕ) (v : Key → F) : Prop :=
  ∀ sq q, equation n v sq q = 0

/-- A weighted digit sum for three high digit populations. -/
@[expose]
def moment (sq : Bool) (f : F → ℕ) : F := ∑ u, (f u : F) * weight sq u

private theorem expand (u v d : F) :
    (u-v+d)^2 = u^2 + v^2 + u*v - d*(u-v) + d^2 :=
  (by decide +kernel : ∀ x y z : F,
    (x-y+z)^2 = x^2 + y^2 + x*y - z*(x-y) + z^2) u v d

theorem rectangle_eq (sq : Bool) (f g : F → ℕ) (d : F) :
    rectangle sq (∑ u, (f u : F)) (∑ v, (g v : F)) d (moment false f)
      (moment false g) (moment true f) (moment true g) =
    ∑ u, ∑ v, (f u : F) * (g v : F) * weight sq (u-v+d) := by
  conv_rhs => rw [sum_comm]
  cases sq <;>
    simp only [rectangle,moment,weight,Bool.false_eq_true,↓reduceIte,expand,
      mul_sub,mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib] <;>
    apply sum_congr rfl <;> intros <;> apply sum_congr rfl <;> intros <;> ring

end ConductorDescent.Interval.Lift
