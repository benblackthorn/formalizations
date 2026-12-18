module

public import ConductorDescent.Interval.Upper.OnlyTwo
import ConductorDescent.Interval.PackSplit

/-!
# The multiplicities of eleven and thirteen in a corrected list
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
  {w : Triple k A} {v : Triple k B}

variable [Group G]

/-- At each nonidentity lag there are `d` thirteen-cycles and `6 - d`
eleven-cycles. For the mixed triples at orders 34, 36 and 38, `d` is
two, four and six respectively. -/
@[expose]
def Counts (k d : ℕ) (A B : G → ℂ) : Prop :=
  ∀ t : G, t ≠ 1 → ∃ S T, rowBag (correctedList A B t) = S + T ∧
    Uniform k 11 S ∧ Uniform k 13 T ∧ S.card = (6 - d) * 11 ∧ T.card = d * 13

theorem counts (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 34 ∨ Fintype.card G = 36 ∨ Fintype.card G = 38)
    (mixed : ¬ (w.q = w.r ∧ w.r = w.s)) (v : Triple k B) :
    Counts k (Fintype.card G - 32) A B := by
  intro t ne
  obtain ⟨L, pack⟩ := Time.lengths (b.lists pair t ne)
  obtain ⟨S, T, eq, l, r⟩ := split_pack pack (only_two b pair n mixed v pack)
  have len := corrected_length A B t
  rw [eq, Multiset.card_add] at len
  obtain ⟨i, si, _⟩ := multipliers l
  obtain ⟨j, sj, _⟩ := multipliers r
  exact ⟨S, T, eq, l, r, by omega, by omega⟩

theorem Counts.six (h : Counts k 6 A B) :
    ∀ t : G, t ≠ 1 → Uniform k 13 (rowBag (correctedList A B t)) := by
  intro t ne
  obtain ⟨S, T, eq, _, r, sz, _⟩ := h t ne
  have empty : S = 0 := Multiset.card_eq_zero.mp sz
  rwa [eq, empty, zero_add]

end ConductorDescent.Interval.Upper
