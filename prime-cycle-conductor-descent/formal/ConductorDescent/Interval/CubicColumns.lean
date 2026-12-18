module

public import ConductorDescent.Interval.CubicRectangle

/-!
# Evaluation of a moment equation

Skipping a rectangle with an empty side leaves the
answer unchanged. For each remaining term use the
appropriate moment, with the carry at a wrap.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine Lift

/-- The time carry correction in the column calculation. -/
@[expose]
def wrap (d : Pack) (s t : Spot) := if s.time < t.time then -d else 0

/-- Contribution from one pair of spots. -/
@[expose]
def part (n : Spot → ℕ) (v : Key → Pack) (sq : Bool) (s t : Spot) : Pack :=
  if n s = 0 ∨ n t = 0 then 0 else
  edge sq (n s) (n t) (wrap (v none) s t)
    (first n v s) (first n v t) (second n v s) (second n v t)

/-- A spot's contribution to a query in each column. -/
@[expose]
def piece (n : Spot → ℕ) (v : Key → Pack) (sq : Bool) (q : Query) (s : Spot) : Pack :=
  match q with
  | .inl (b,x) =>
    if s.side = b ∧ s.time = x then
      if sq then second n v s else first n v s
    else 0
  | .inr (r,up,c) =>
    if up && !s.upper then 0 else part n v sq s (target s r up c)

/-- All columns of a single equation. -/
@[expose]
def columns (n : Spot → ℕ) (v : Key → Pack) (sq : Bool) (q : Query) : Pack :=
  (spots.map (piece n v sq q)).sum

variable {φ : Pack → F} (h : Reader φ) {sq : Bool}
  (mul : sq = true → ∀ p q, φ (p*q) = φ p * φ q)

include h

private theorem wrap_read (d : Pack) (s t : Spot) :
    φ (wrap d s t) = debt (φ d) s.time t.time := by
  unfold wrap debt
  split
  · exact h.neg d
  exact h.zero

include mul

private theorem part_read (n : Spot → ℕ) (v : Key → Pack) (s t : Spot) :
    φ (part n v sq s t) = rectangle sq (n s) (n t) (debt (φ (v none)) s.time t.time)
      (X n (φ ∘ v) s) (X n (φ ∘ v) t) (Y n (φ ∘ v) s) (Y n (φ ∘ v) t) := by
  unfold part
  split
  next e =>
    rcases e with z | z <;> simp [h.zero,rectangle,X,Y,restrict,active,z]
  rw [h.edge sq mul,wrap_read h,h.first,h.first]
  cases sq
  · rfl
  rw [h.second (mul rfl),h.second (mul rfl)]

theorem Reader.piece (n : Spot → ℕ) (v : Key → Pack) (q : Query) (s : Spot) :
    φ (piece n v sq q s) = term n (φ ∘ v) sq q s := by
  rcases q with ⟨b,x⟩ | ⟨r,up,c⟩
  · simp only [Cubic.piece,term]
    split
    · cases sq
      · exact h.first _ _ _
      exact h.second (mul rfl) _ _ _
    exact h.zero
  · simp only [Cubic.piece,term]
    split
    · exact h.zero
    exact part_read h mul _ _ _ _

theorem Reader.columns (n : Spot → ℕ) (v : Key → Pack) (q : Query) :
    φ (columns n v sq q) = equation n (φ ∘ v) sq q := by
  rw [Cubic.columns,h.sum,List.map_map,equation]
  simp only [Function.comp_def,h.piece mul]

end ConductorDescent.Interval.Cubic
