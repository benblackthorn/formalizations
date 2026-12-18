module

public import ConductorDescent.Interval.Upper.TripleTable
import Mathlib.Tactic.FinCases

/-!
# Sites of the three blocks and the possible singleton
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}

namespace Triple

variable (w : Triple k A)

/-- Entries of each block, after the mark has been removed. -/
@[expose]
noncomputable def part (i : Fin 3) : Multiset ℂ :=
  ![w.X, cycleBag w.r w.c, cycleBag w.s w.d] i

/-- Prime length of the original block. -/
@[expose]
def width (i : Fin 3) : ℕ := ![w.q, w.r, w.s] i

/-- Rotation of the original block. -/
@[expose]
noncomputable def phase (i : Fin 3) : ℂ := ![w.a, w.c, w.d] i

/-- A positive row has one site outside the blocks. -/
@[expose]
noncomputable def remainder : Multiset ℂ := if w.e = 0 then {1} else 0

theorem partition : rowBag A = w.part 0 + (w.part 1 + (w.part 2 + w.remainder)) := by
  change rowBag A = w.X + (cycleBag w.r w.c + (cycleBag w.s w.d + _))
  rcases w.layout with ⟨e, _, _, eq⟩ | ⟨e, _, _, eq⟩
  · simpa [remainder, e] using eq
  rw [eq, remainder, e, ite_eq_left rfl]
  ac_rfl

theorem facts (i : Fin 3) :
    (w.width i).Prime ∧ w.width i ∣ k ∧ w.phase i ∈ roots k ∧
    w.part i ≤ cycleBag (w.width i) (w.phase i) ∧ w.width i ≤ (w.part i).card + 1 := by
  fin_cases i
  · refine ⟨w.qp, w.qd, w.ha, w.first.1, ?_⟩
    change w.q ≤ w.X.card + 1
    have := w.first.2
    have := w.mark
    omega
  · refine ⟨w.rp, w.rd, w.hc, le_rfl, ?_⟩
    change w.r ≤ (cycleBag w.r w.c).card + 1
    rw [card_cycleBag]
    omega
  refine ⟨w.sp, w.sd, w.hd, le_rfl, ?_⟩
  change w.s ≤ (cycleBag w.s w.d).card + 1
  rw [card_cycleBag]
  omega

end Triple

/-- A disjoint realization of the three blocks. -/
structure Located (w : Triple k A) where
  /-- Actual sites occupied by each of the three blocks. -/
  sites : Fin 3 → Finset G
  /-- Singleton site for a positive row, or the empty set for a negative row. -/
  rest : Finset G
  values : ∀ i, (sites i).val.map A = w.part i
  outside : rest.val.map A = w.remainder
  covers : ∀ x, x ∈ rest ∨ ∃ i, x ∈ sites i
  apart : ∀ i j, i ≠ j → Disjoint (sites i) (sites j)
  separate : ∀ i, Disjoint (sites i) rest

end ConductorDescent.Interval.Upper
