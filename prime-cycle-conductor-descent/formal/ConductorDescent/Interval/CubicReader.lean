module

public import ConductorDescent.Interval.CubicPack

/-!
# Linear functions on the encoded vectors

An additive reader will allow us to interpret a vector
both as a linear form on the original variables and as
a table of values on test points.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine

/-- Properties needed for the linear equations. -/
structure Reader (φ : Pack → F) : Prop where
  zero : φ 0 = 0
  neg : ∀ p, φ (-p) = -φ p
  add : ∀ p q, φ (p+q) = φ p + φ q

theorem Pack.reader (i : ℕ) : Reader (read i) := ⟨read_zero i,read_neg i,read_add i⟩

/-- Multiply by the reduction of a natural number modulo three. -/
@[expose]
def Pack.scale (x : Pack) (a : ℕ) : Pack :=
  if a % 3 = 0 then 0 else if a % 3 = 1 then x else -x

variable {φ : Pack → F} (h : Reader φ)

include h

theorem Reader.sub (p q : Pack) : φ (p-q) = φ p - φ q := by
  change φ (p + -q) = _
  rw [h.add,h.neg,sub_eq_add_neg]

theorem Reader.scale (x : Pack) (a : ℕ) : φ (x.scale a) = φ x * (a : F) := by
  rw [Pack.scale,← ZMod.natCast_mod]
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with e | e | e
  · simp [e,h.zero]
  · simp [e]
  rw [e,show ((2 : ℕ) : F) = -1 by decide]
  simp [h.neg]

theorem Reader.sum (l : List Pack) : φ l.sum = (l.map φ).sum := by
  induction l with
  | nil => exact h.zero
  | cons p l ih => rw [List.sum_cons,h.add,ih,List.map_cons,List.sum_cons]

end ConductorDescent.Interval.Cubic
