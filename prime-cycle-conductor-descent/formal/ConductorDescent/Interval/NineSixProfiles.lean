module

public import ConductorDescent.Interval.NineProfiles

/-!
# Profiles with one marked endpoint per rectangle

The orientation may be different in the two products. The
total capacity is twelve occupied lags. The midpoint test rules
out four of these in a single bin.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

/-- Population triples for the six sites left after marking. -/
@[expose]
def six : List Triple :=
  (List.range 7).flatMap fun i => (List.range (7 - i)).map fun j => (i, j, 6 - i - j)

/-- A marked rectangle has six sources and seven targets, or the reverse. -/
@[expose]
def products : List Profile :=
  six.flatMap fun x => triples.flatMap fun y => [profile x y, profile y x]

/-- Minimum supports must fit within twelve lags. -/
@[expose]
def admissibleSix (x : Profile) : Bool :=
  decide (x.1.2.1 + x.2.1.2.1 + x.2.2.2.1 ≤ 12)

/-- The list for a single marked rectangle. -/
@[expose]
def small : List Profile := products.filter admissibleSix

/-- A forced excess occupies every lag in the bin. -/
@[expose]
def minSix (x : Triple) : ℕ := max x.2.1 (if 9 < x.2.2 then 9 else 0)

/-- Test the pooled mass at one quotient point. -/
@[expose]
def paired (x y : Triple) : Bool :=
  let m := x.1 + y.1
  decide (m % 7 = 0) && decide (7 * minSix x ≤ m) && decide (7 * minSix y ≤ m) &&
    decide (m ≤ 63) && decide (m ≠ 28)

/-- Check all three displacements. -/
@[expose]
def pairSix (x y : Profile) : Bool :=
  paired x.1 y.1 && paired x.2.1 y.2.1 && paired x.2.2 y.2.2

theorem marked_mem {a b c : ℕ} (sum : a + b + c = 6) : (a, b, c) ∈ six := by
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), by
    rw [show 6 - a - b = c by omega]⟩

theorem admitSix {x y : Triple} (h : (x ∈ six ∧ y ∈ triples) ∨ (y ∈ six ∧ x ∈ triples))
    (ok : admissibleSix (profile x y)) : profile x y ∈ small := by
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ?_, ok⟩
  rcases h with ⟨l, r⟩ | ⟨l, r⟩
  · exact ⟨x, l, List.mem_flatMap.mpr ⟨y, r, by simp⟩⟩
  exact ⟨y, l, List.mem_flatMap.mpr ⟨x, r, by simp⟩⟩

end ConductorDescent.Interval.Nine
