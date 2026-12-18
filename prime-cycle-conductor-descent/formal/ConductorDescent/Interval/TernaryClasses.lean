module

import ConductorDescent.Interval.TernaryInvariant
public import ConductorDescent.Interval.TernaryLists
import ConductorDescent.Interval.ClassMoves

/-!
# The ternary classes at order eight

The two finite lists cover all normalized pairs. Within either list the
necessary moves use just translations, exchange and the individual adjoints.
The lag invariant keeps the lists apart even under the other moves.
-/

public section

namespace ConductorDescent.Interval.Ternary

open ClassMoves

private theorem translate {P : Pair} {Q : CyclicPair 8} (h : Q ∈ cyclicClass 3 P)
    (s t : CyclicTime 8) :
    (fun x => Q.1 (x * s), fun x => Q.2 (x * t)) ∈ cyclicClass 3 P :=
  advance (by decide) (by decide) h (Or.inl ⟨s, t, rfl⟩)

variable {ω : ℂ}

private theorem small_moves (h : IsPrimitiveRoot ω 3) :
    small ω ⊆ cyclicClass 3 ⟨_, first_pair h⟩ := by
  rintro _ ⟨⟨b, s, t⟩, rfl⟩
  have start := self ⟨_, first_pair h⟩
  cases b with
  | false => exact translate start (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)
  | true =>
    have swap := advance (by decide) (by decide)
      (R := (row ω second, row ω first)) start
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    exact translate swap (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)

private theorem large_moves (h : IsPrimitiveRoot ω 3) :
    large ω ⊆ cyclicClass 3 ⟨_, repeated_pair h⟩ := by
  rintro _ ⟨⟨⟨a, s⟩, ⟨b, t⟩⟩, rfl⟩
  let A := row ω (if a then reversed else repeated)
  let B := row ω (if b then reversed else repeated)
  have start := self ⟨_, repeated_pair h⟩
  have left : (A, row ω repeated) ∈ cyclicClass 3 ⟨_, repeated_pair h⟩ := by
    cases a with
    | false => exact start
    | true =>
      apply advance (by decide : 0 < 3) (by decide) start
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext (adjoint_repeated h) rfl)))))
  have both : (A, B) ∈ cyclicClass 3 ⟨_, repeated_pair h⟩ := by
    cases b with
    | false => exact left
    | true =>
      apply advance (by decide : 0 < 3) (by decide) left
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext rfl (adjoint_repeated h))))))
  exact translate both (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)

private theorem lists (h : IsPrimitiveRoot ω 3) :
    cyclicClass 3 ⟨_, first_pair h⟩ = small ω ∧
    cyclicClass 3 ⟨_, repeated_pair h⟩ = large ω := by
  have dis := Set.disjoint_left.mp (classes_disjoint h)
  constructor
  · refine Set.Subset.antisymm ?_ (small_moves h)
    intro Q hq
    exact (covers h (normalized hq)).resolve_right fun hl => dis hq (large_moves h hl)
  · refine Set.Subset.antisymm ?_ (large_moves h)
    intro Q hq
    exact (covers h (normalized hq)).resolve_left fun hs => dis (small_moves h hs) hq

/-- The two sizes and both representatives on the stated sides of the partition. -/
theorem class_table (h : IsPrimitiveRoot ω 3) :
    TernaryClassesAtEight (small ω) (large ω) ∧
    (row ω first, row ω second) ∈ small ω ∧ (row ω repeated, row ω repeated) ∈ large ω := by
  obtain ⟨l, r⟩ := lists h
  refine ⟨⟨?_, small_size h, large_size h⟩, l ▸ self ⟨_, first_pair h⟩,
    r ▸ self ⟨_, repeated_pair h⟩⟩
  ext C
  constructor
  · rintro ⟨P, rfl⟩
    rcases covers h P.2 with left | right
    · exact Or.inl ((same_class ⟨_, first_pair h⟩ P (small_moves h left)).trans l)
    · exact Or.inr ((same_class ⟨_, repeated_pair h⟩ P (large_moves h right)).trans r)
  · rintro (eq | eq)
    · exact ⟨⟨_, first_pair h⟩, l.trans eq.symm⟩
    · exact ⟨⟨_, repeated_pair h⟩, r.trans (Set.mem_singleton_iff.mp eq).symm⟩

/-- Restoring all translates gives 384 ordered pairs. -/
theorem total (h : IsPrimitiveRoot ω 3) :
    (normalizedPairs 3 (CyclicTime 8)).encard = 384 := by
  have dis : Disjoint (small ω) (large ω) :=
    (classes_disjoint h).mono (small_moves h) (large_moves h)
  have eq : normalizedPairs 3 (CyclicTime 8) = small ω ∪ large ω := by
    refine Set.Subset.antisymm (fun _ => covers h) ?_
    rintro Q (l | r)
    · exact normalized (small_moves h l)
    · exact normalized (large_moves h r)
  rw [eq, Set.encard_union_eq dis, small_size h, large_size h]
  norm_num

end ConductorDescent.Interval.Ternary
