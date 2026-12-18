module

public import ConductorDescent.Applications.MotionDigits
public import ConductorDescent.Applications.MotionProjected

/-!
# The directed digit lists

For each degree, take the digits on each row, on each moving
mask, and on the edges of displacement one at each nonzero lag.
These are four site lists and twenty-eight edge lists.
-/

public section

namespace ConductorDescent.Motion

/-- A digit moment on the moving sites in one row. -/
@[expose]
def movingMoment (U : Heights) (u : ResidueWord) (k : ℕ) : ZMod 5 :=
  ∑ i, if U i = 0 then 0 else u i ^ k

/-- A digit moment on the edges of displacement one at a right lag. -/
@[expose]
def directedMoment (U : Heights) (u : ResidueWord) (k : ℕ) (t : CyclicTime 29) : ZMod 5 :=
  ∑ i, if difference U t i = 1 then (u i - u (i * t)) ^ k else 0

/-- The thirty-two vanishing conditions in degree k. -/
structure ListTests (U V : Heights) (u v : ResidueWord) (k : ℕ) : Prop where
  first : ∑ i, u i ^ k = 0
  second : ∑ i, v i ^ k = 0
  firstMoving : movingMoment U u k = 0
  secondMoving : movingMoment V v k = 0
  lags : ∀ t, t ≠ 1 → directedMoment U u k t + directedMoment V v k t = 0

/-- A possible nonzero solution to the two orientation choices
and the first two degrees of the list equations. -/
structure Candidate (S T : Finset (ZMod 29)) (s : ℤ) (i : ZMod 29)
    (u v : ResidueWord) : Prop where
  pivot : u (Multiplicative.ofAdd i) = 0
  nonzero : (∃ j, u j ≠ 0) ∨ ∃ j, v j ≠ 0
  projections : Projected (signed S 1) (signed T s) u v
  linear : ListTests (signed S 1) (signed T s) u v 1
  quadratic : ListTests (signed S 1) (signed T s) u v 2

variable {U V : Heights} {u v : ResidueWord} {k : ℕ}
variable {S T : Finset (ZMod 29)} {s : ℤ} {i : ZMod 29}

theorem Moments.tests (h : Moments U V u v k) : ListTests U V u v k := by
  constructor
  · simpa only [one_mul] using h.first (fun _ => 1)
  · simpa only [one_mul] using h.second (fun _ => 1)
  · simpa only [movingMoment, ite_mul, zero_mul, one_mul] using
      h.first (fun x => if x = 0 then 0 else 1)
  · simpa only [movingMoment, ite_mul, zero_mul, one_mul] using
      h.second (fun x => if x = 0 then 0 else 1)
  intro t _
  simpa only [directedMoment, ite_mul, zero_mul, one_mul] using
    h.lags (fun x => if x = 1 then 1 else 0) t

theorem Digits.candidate (h : Digits S T s i u v) : Candidate S T s i u v :=
  ⟨h.pivot, Or.inl h.first, h.pencil.projected, (h.moments 1 (by decide)).tests,
    (h.moments 2 (by decide)).tests⟩

end ConductorDescent.Motion
