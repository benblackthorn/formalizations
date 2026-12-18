module

public import ConductorDescent.Interval.Small.Nine.Matrix

/-!
# Testing the quotient of order three and its lifts
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

/-- Split a list into parts, choosing exactly n positions for the first part. -/
@[expose]
def selections : ℕ → List ℕ → List (List ℕ × List ℕ)
  | 0, a => [([], a)]
  | _ + 1, [] => []
  | n + 1, a :: l => ((selections n l).map fun (x,y) => (a::x,y)) ++
      ((selections (n+1) l).map fun (x,y) => (x,a::y))

/-- Put occurrence zero in the first fibre. The order within a fibre is fixed. -/
@[expose]
def trios : List (List ℕ × List ℕ × List ℕ) :=
  (selections 2 [1,2,3,4,5,6,7,8]).flatMap fun (x,r) =>
    (selections 3 r).map (fun (y,z) => (0::x,y,z))

/-- Read the occurrence number at position i, defaulting to zero outside the list. -/
@[expose]
def atSite (a : List ℕ) (i : ℕ) := a[i]?.getD 0

/-- Sum a function over the three listed occurrences of a fibre. -/
@[expose]
def three (a : List ℕ) (f : ℕ → ℕ) := f (atSite a 0) + f (atSite a 1) + f (atSite a 2)

/-- Packed selector for the nine pairs directed from fibre a to fibre b. -/
@[expose]
def block (a b : List ℕ) : ℕ :=
  three a (fun i => 1 <<< (522*(8-i))) * three b (fun j => 1 <<< (58*(8-j)))

/-- Selector for all 27 ordered pairs between successive fibres. -/
@[expose]
def mask (a b c : List ℕ) := block a b + block b c + block c a

/-- Quotient selector and ordering of the nine occurrences for each partition. -/
@[expose]
def masks : List (ℕ × List ℕ) :=
  trios.map fun (a,b,c) => (mask a b c, a ++ b ++ c)

/-- Reverse any of the three orientations. -/
@[expose]
def loc (b i j : ℕ) := i * 3 + (if (b >>> i) % 2 = 0 then j % 3 else (2 * j) % 3)

/-- With the first increment zero, the other two can be d and m-d. -/
@[expose]
def coordinate (m d i : ℕ) := if i = 0 then 0 else if i = 1 then d else (m+3-d)%3

/-- The shifts within one fibre and across successive fibres. -/
@[expose]
def fiber (b m d w l : ℕ) : ℕ :=
  let i := l / 3
  let j := l % 3
  let a := loc b i j
  let r := (i + 1) % 3
  let k := j + coordinate m d i + w
  19 * edge a (loc b i (j+1)) + 127 * edge a (loc b r k) + 977 * edge a (loc b r (k+1))

/-- Three lift selectors for the chosen orientations and increments, with scale m+1. -/
@[expose]
def panel (b m d : ℕ) :=
  (nine (fiber b m d 0), nine (fiber b m d 1), nine (fiber b m d 2), m+1)

/-- Enumerate the 48 choices of orientation bits, carry and free increment. -/
@[expose]
def shifts : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun b => (List.range 2).flatMap fun m =>
    (List.range 3).map fun d => panel b m d

/-- Middle of the three unsigned scores, independent of their order. -/
@[expose]
def median (a b c : ℕ) := a+b+c - min a (min b c) - max a (max b c)

end ConductorDescent.Interval.Small.NineSites
