module

public import ConductorDescent.Applications.PlaneEdges

/-!
# Sieve on pairs of lists of five slots

Group the directed edges by their nonzero differences. At any
fixed multiplier a failed centered lift has two edges in one
bin with different orders of their centered endpoints.
-/

public section

namespace ConductorDescent.Plane

/-- Ordered pairs of positions with a given difference. -/
@[expose]
def edges (x : ℕ → ℕ) (d : ℕ) : List (ℕ × ℕ) :=
  (List.range 9).flatMap fun i => ((List.range 9).filter
    fun j => (x i + 25 - x j) % 25 == d).map fun j => (i, j)

/-- Union of bit sets indexed by a list. -/
@[expose]
def unionList {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: l => f a ||| unionList f l

/-- An edge increasing in the centered interval. -/
@[expose]
def rising (x : ℕ → ℕ) (d : ℕ) (e : ℕ × ℕ) : Bool :=
  (d * x e.1 + 12) % 25 < (d * x e.2 + 12) % 25

/-- Two realized edges with opposite order. -/
@[expose]
def clash (x : ℕ → ℕ) (d : ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  unionList (fun e => if rising x d e then together e.1 e.2 else 0) E &&&
    unionList (fun e => if rising x d e then 0 else together e.1 e.2) E

/-- Some occupied edge at this difference, other than e. -/
@[expose]
def other (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : ℕ :=
  unionList (fun p => if p == e then 0 else together p.1 p.2) E

/-- One occupied edge, occurring only once. -/
@[expose]
def lonely (E : List (ℕ × ℕ)) : ℕ :=
  unionList (fun e => omitBits (unique e.1 e.2) (other E e)) E

/-- Require one clash at each of the indicated powers. -/
@[expose]
def failures (x : ℕ → ℕ) (L : List (List (ℕ × ℕ))) : ℕ → ℕ
  | 0 => all
  | d + 1 => failures x L d &&& unionList (clash x (d + 1)) L

/-- Allocations having both repeated incidences and no centered lift. -/
@[expose]
def candidates (x : ℕ → ℕ) : ℕ :=
  let L := (List.range 12).map fun d => edges x (d + 1)
  omitBits (failures x L 12) (unionList lonely L)

end ConductorDescent.Plane
