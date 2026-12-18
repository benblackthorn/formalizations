module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Interval.NineExpansion

/-!
# Profiles of a seven-by-seven rectangle over three bins

The first component of each column is its mass. The second
bounds the number of contributing lags below, and the third
is the largest sum of two opposing fibre populations.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

export Packed (Triple)

/-- The three column statistics at each of three quotient lags. -/
abbrev Profile := Triple × Triple × Triple

/-- Advance by one column cyclically. -/
@[expose]
def shift (x : Triple) : Triple := (x.2.1, x.2.2, x.1)

/-- Take the stronger of the support bounds from the two endpoints. -/
@[expose]
def span (i j : ℕ) : ℕ := max (width i j) (width j i)

/-- Mass, minimum support, and maximum sum of opposing populations. -/
@[expose]
def column (x y : Triple) : Triple :=
  (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2,
    max (span x.1 y.1) (max (span x.2.1 y.2.1) (span x.2.2 y.2.2)),
    max (x.1 + y.1) (max (x.2.1 + y.2.1) (x.2.2 + y.2.2)))

/-- Read both triples against each other at all three displacements. -/
@[expose]
def profile (x y : Triple) : Profile :=
  (column x y, column x (shift y), column x (shift (shift y)))

/-- The three lower bounds on occupied lags sum to at most fourteen. -/
@[expose]
def admissible (x : Profile) : Bool :=
  decide (x.1.2.1 + x.2.1.2.1 + x.2.2.2.1 ≤ 14)

/-- The tests on one projected column of the two rectangles. -/
@[expose]
def compatible (x y : Triple) : Bool :=
  decide ((x.1 + y.1) % 7 = 0) &&
  decide (7 * x.2.1 ≤ x.1 + y.1) && decide (7 * y.2.1 ≤ x.1 + y.1) &&
  decide (x.2.2 + y.2.2 ≤ 25)

/-- The tests on all three quotient lags. -/
@[expose]
def possible (x y : Profile) : Bool :=
  compatible x.1 y.1 && compatible x.2.1 y.2.1 && compatible x.2.2 y.2.2

/-- All triples of total seven. -/
@[expose]
def triples : List Triple :=
  (List.range 8).flatMap fun i => (List.range (8 - i)).map fun j => (i, j, 7 - i - j)

/-- All ordered profiles passing the one-rectangle support bound. -/
@[expose]
def candidates : List Profile :=
  (triples.flatMap fun x => triples.map (profile x)).filter admissible

theorem population_mem {a b c : ℕ} (sum : a + b + c = 7) : (a, b, c) ∈ triples := by
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), by
    rw [show 7 - a - b = c by omega]⟩

theorem candidate {x y : Triple} (hx : x ∈ triples) (hy : y ∈ triples)
    (legal : admissible (profile x y)) : profile x y ∈ candidates :=
  List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩, legal⟩

end ConductorDescent.Interval.Nine
