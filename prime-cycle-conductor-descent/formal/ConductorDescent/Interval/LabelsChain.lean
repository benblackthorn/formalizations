module

public import ConductorDescent.Interval.LabelsMass
import ConductorDescent.Interval.AtomOrders
import ConductorDescent.Interval.AtomChain

/-!
# A second necessary test on a label list

At the three small time orders a directed difference cannot occur
exactly twice if its two incidences form a chain of full slots in
one row. This weaker form of the two-incidence test is enough here.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G] {J : Type v}
  {a b : J → Label k} {A B : Slots p J G} {i j l : J}

/-- The two edges of a directed chain account for a whole nonzero bin. -/
@[expose]
def Chain (a b : J → Label k) (i j l : J) : Prop :=
  let d := a i - a j
  d ≠ 0 ∧ a j - a l = d ∧
    (∀ x y, gap a x y = d → (x = some i ∧ y = some j) ∨ (x = some j ∧ y = some l)) ∧
    (∀ x y, gap b x y ≠ d)

theorem chain_counting (A : Slots p J G) (h : Chain a b i j l) (t : G) :
    A.terms a (a i - a j) t = cuts (A.sites (some i)) (A.sites (some j)) t +
      cuts (A.sites (some j)) (A.sites (some l)) t := by
  obtain ⟨nz, eq, pairs, _⟩ := h
  rw [Slots.terms, cuts, cuts, ← card_union_of_disjoint]
  · apply congrArg Finset.card
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, Slots.mem_sites]
    refine ⟨pairs _ _, ?_⟩
    rintro (⟨u, v⟩ | ⟨u, v⟩) <;> rw [u, v]
    · rfl
    exact eq
  apply disjoint_left.mpr
  intro x hx hy
  have u := A.mem_sites.mp (mem_filter.mp hx).1
  have v := A.mem_sites.mp (mem_filter.mp hy).1
  exact nz (sub_eq_zero.mpr (congrArg a (Option.some.inj (u.symm.trans v))))

theorem no_chain (pp : p.Prime) (lo : 11 ≤ p) (hi : p ≤ 17)
    (n : Fintype.card G = 4 * p - 1) (dv : Slots.Divisible A B a b) (i j l : J) :
    ¬ Chain a b i j l := by
  intro h
  let : CommGroup G := { ‹Group G› with mul_comm := Atom.commutative pp lo hi n }
  have card (x : J) : (A.sites (some x)).card = p := by simpa using A.card_sites pp.pos (some x)
  refine Atom.no_chain pp lo hi n (card i) (card j) (card l) (fun t => ?_)
  simpa only [chain_counting A h t, Slots.terms_zero B b h.2.2.2, Nat.add_zero] using dv _ h.1 t

end ConductorDescent.Interval.Labels
