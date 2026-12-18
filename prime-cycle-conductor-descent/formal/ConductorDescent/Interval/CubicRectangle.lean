module

public import ConductorDescent.Interval.CubicReader
public import ConductorDescent.Interval.LiftRules

/-!
# Computing both moment equations in columns

Reading a single component of a product is needed
only for second moments. First moments can be read
by any additive reader.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine Lift

/-- Active entries of an assignment in parallel columns. -/
@[expose]
def masked (n : Spot → ℕ) (v : Key → Pack) (k : Key) : Pack :=
  if active n k then v k else 0

/-- The first moment columns. -/
@[expose]
def first (n : Spot → ℕ) (v : Key → Pack) (s : Spot) : Pack :=
  masked n v (some (false,s))

/-- The second moment columns after the singleton substitutions. -/
@[expose]
def second (n : Spot → ℕ) (v : Key → Pack) (s : Spot) : Pack :=
  if n s = 1 then first n v s * first n v s else masked n v (some (true,s))

/-- Expansion of one directed difference in all columns. -/
@[expose]
def edge (sq : Bool) (a b : ℕ) (d x y z w : Pack) : Pack :=
  let t := x.scale b - y.scale a
  if sq then z.scale b + w.scale a + x*y - d*t + ((d*d).scale a).scale b
    else t + (d.scale a).scale b

variable {φ : Pack → F} (h : Reader φ)

include h

theorem Reader.masked (n : Spot → ℕ) (v : Key → Pack) (k : Key) :
    φ (masked n v k) = restrict n (φ ∘ v) k := by
  unfold Cubic.masked restrict
  split
  · rfl
  exact h.zero

theorem Reader.first (n : Spot → ℕ) (v : Key → Pack) (s : Spot) :
    φ (first n v s) = X n (φ ∘ v) s := h.masked _ _ _

theorem Reader.second (mul : ∀ p q, φ (p*q) = φ p * φ q) (n : Spot → ℕ)
    (v : Key → Pack) (s : Spot) : φ (second n v s) = Y n (φ ∘ v) s := by
  unfold Cubic.second Y
  split
  · rw [mul,h.first,sq]
  exact h.masked _ _ _

theorem Reader.edge (sq : Bool) (mul : sq = true → ∀ p q, φ (p*q) = φ p * φ q)
    (a b : ℕ) (d x y z w : Pack) :
    φ (edge sq a b d x y z w) = rectangle sq a b (φ d) (φ x) (φ y) (φ z) (φ w) := by
  cases sq
  · simp only [Cubic.edge,rectangle,Bool.false_eq_true,↓reduceIte,h.add,h.sub,h.scale]
    ring
  simp only [Cubic.edge,rectangle,↓reduceIte,h.add,h.sub,h.scale,mul rfl]
  ring

end ConductorDescent.Interval.Cubic
