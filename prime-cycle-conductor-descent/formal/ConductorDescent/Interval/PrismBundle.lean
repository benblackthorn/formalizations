module

public import ConductorDescent.Interval.PrismClose

/-!
# Grouping the first-frequency tests by three-fibre populations

For each mask pair retain a possible marked word in each row.
The power test determines at most one. Entries for which it
allows none have an empty list. The cross equation is still
required after these tests.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- The representative index and the two masks. -/
abbrev Case := Fin 16 × ℕ × ℕ

/-- Mask pairs from the trace tests. -/
@[expose]
def cases : List Case :=
  (List.finRange 16).flatMap fun j => (survivors j).map (j,·)

/-- The first digit is a singleton time. A later digit gives the missing
time for a split pair or, after subtracting three, the repeated time. -/
@[expose]
def word (x : Fin 3) (l : List ℕ) : List Nine.Triple :=
  (if x = 0 then (1,0,0) else if x = 1 then (0,1,0) else (0,0,1)) ::
    l.map fun m => copies ⟨m%3,by omega⟩ (decide (3 ≤ m))

/-- Both marked words, before checking the cross equation. -/
@[expose]
def proposed : Case → List Row
  | (6,0,0) => [(word 2 [1,4,3,3,4,1],word 1 [2,5,3,3,5,2])]
  | (14,77,108) => [(word 0 [2,0,2,0,0,0],word 2 [2,2,2,1,2,1])]
  | (14,86,90) => [(word 1 [1,2,2,1,1,1],word 0 [0,0,0,1,1,0])]
  | (14,90,86) => [(word 0 [0,0,0,2,2,0],word 2 [2,1,1,2,2,2])]
  | (14,99,113) => [(word 0 [0,2,0,0,0,2],word 2 [1,2,2,2,1,2])]
  | (14,108,77) => [(word 1 [1,1,1,2,1,2],word 0 [1,0,1,0,0,0])]
  | (14,113,99) => [(word 1 [2,1,1,1,2,1],word 0 [0,1,0,0,0,1])]
  | (15,17,17) => [(word 0 [5,2,2,5,0,1],word 0 [4,1,1,4,0,2])]
  | _ => []

/-- A power test and the list of permitted marked words. -/
abbrev Request := (R × R) × List (List Nine.Triple)

/-- Both rows of each case, placed in the same list for testing. -/
@[expose]
def demands : List (Nine.Triple × Request) :=
  cases.flatMap fun k =>
    let p := odd k.1 k.2
    let a := first p.1
    let b := first p.2
    [(total p.1,weights a b,(proposed k).map Prod.fst),
     (total p.2,weights b a,(proposed k).map Prod.snd)]

/-- The tests sharing the given unmarked population. -/
@[expose]
def bucket (t : Nine.Triple) : List Request :=
  (demands.filter fun k => decide (k.1 = t)).map Prod.snd

/-- Retain a word at every occurrence of a compatible power. -/
@[expose]
def audited (qs : List Request) (w : List Nine.Triple) : Bool :=
  let z := power (first w)
  qs.all fun q => q.1.1*z != q.1.2 || decide (w ∈ q.2)

/-- The common word list for a given bucket. -/
@[expose]
def tests (t : Nine.Triple) := words (complement t) (marks 2)

end ConductorDescent.Interval.Prism
