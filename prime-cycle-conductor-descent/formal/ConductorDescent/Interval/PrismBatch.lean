module

public import ConductorDescent.Interval.PrismMixed

/-!
# Divide an even-grade check at a chosen prefix length

All entries of the second spectrum list are tested
for each entry in the indicated part of the first.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Absence of a compatible entry from the second row. -/
@[expose]
def failed (y : Nine.Triple) (a : Spectrum) : Bool :=
  (candidates 1 y).all fun b => !(passes a b)

theorem combine {α : Type} {xs : List α} {f : α → Bool} {i n : ℕ}
    (a : ((xs.drop i).take n).all f = true)
    (b : (xs.drop (i+n)).all f = true) :
    (xs.drop i).all f = true := by
  rw [← List.drop_drop] at b
  rw [← List.take_append_drop n (xs.drop i), List.all_append, a, b, Bool.true_and]

theorem done {x y : Nine.Triple}
    (h : (candidates 2 x).all (failed y) = true) : reject x y = true := h

end ConductorDescent.Interval.Prism
