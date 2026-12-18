module

public import ConductorDescent.Applications.PentagonInitial

/-!
# Combining three verified stages

Use the same alphabet and score width throughout the three
comparisons. The first stage reads the four-slot inventories.
The second and third read the reports retained by their
predecessors.
-/

public section

namespace ConductorDescent.Pentagon.Grid

/-- The shared parameters of an alphabet comparison. -/
structure Schedule where
  /-- The number of pentagon labels in the common alphabet of size 5q. -/
  q : ℕ
  /-- The common prime modulus for the three character comparisons. -/
  p : ℕ
  /-- The bit width of one product residue at every resolution. -/
  places : ℕ
  /-- The common base for the four digit characters at each resolution. -/
  letter : ℕ
  /-- The two-column time character sends one step to this residue, minus one. -/
  t₂ : ℕ
  /-- The time character base whose square is minus one at four columns. -/
  t₄ : ℕ
  /-- The time character base whose fourth power is minus one at eight columns. -/
  t₈ : ℕ
  /-- Whether all three stages test the projected half-turn symmetry. -/
  turn : Bool

namespace Schedule

/-- Comparison at two time columns. -/
@[expose]
def first (a : Schedule) : Stage :=
  ⟨a.q, 1, a.p, a.t₂, a.letter, a.places, 0, a.turn, inputs a.q⟩

/-- Comparison at four time columns. -/
@[expose]
def second (a : Schedule) (xs : List ℕ) : Stage :=
  ⟨a.q, 2, a.p, a.t₄, a.letter, a.places, 4*a.places, a.turn, xs⟩

/-- Comparison at eight time columns. -/
@[expose]
def third (a : Schedule) (ys : List ℕ) : Stage :=
  ⟨a.q, 4, a.p, a.t₈, a.letter, a.places, 4*a.places + 4*a.places, a.turn, ys⟩

theorem exclusion {a : Schedule} [NeZero a.q] {turn : Prop} {extra : Stock a.q → Stock a.q → Prop}
    {xs ys : List ℕ} (ht : a.turn = true → turn) (h₁ : a.first.Verified xs)
    (h₂ : (a.second xs).Verified ys) (h₃ : (a.third ys).Verified []) : Exclusion turn extra := by
  let : NeZero a.first.q := inferInstanceAs (NeZero a.q)
  let : NeZero (a.second xs).q := inferInstanceAs (NeZero a.q)
  let : NeZero (a.third ys).q := inferInstanceAs (NeZero a.q)
  let : NeZero a.first.k := inferInstanceAs (NeZero 1)
  let : NeZero (a.second xs).k := inferInstanceAs (NeZero 2)
  let : NeZero (a.third ys).k := inferInstanceAs (NeZero 4)
  exact rounds_exclude (fun _ _ h => all_inputs h) (h₁.round ht) (h₂.round ht) (h₃.round ht)

end Schedule

end ConductorDescent.Pentagon.Grid
