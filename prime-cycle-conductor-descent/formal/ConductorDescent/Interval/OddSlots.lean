module

public import ConductorDescent.Interval.ParityCuts
public import ConductorDescent.Interval.SlotTests

/-!
# Coordinates for a pair of odd slots

Decompose an odd support into two disjoint slots. Each projected
population counts the colours at the corresponding projected sites.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v w

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {J : Type v} [Fintype J] {H : Type w} [Group H]
  {a b : J → ℤ} {i j : J}

theorem even_labels (empty : (oddSites b).card = 0) (l : Option J) :
    Even (l.elim 0 b) := by
  cases l with
  | none => exact ⟨0, rfl⟩
  | some k =>
    apply Int.not_odd_iff_even.mp
    intro h
    have mem : k ∈ oddSites b := mem_filter.mpr ⟨mem_univ _, h⟩
    rw [card_eq_zero.mp empty] at mem
    exact notMem_empty _ mem

theorem even_gap (empty : (oddSites b).card = 0) (l m : Option J)
    {d : ℤ} (hd : Odd d) : gap b l m ≠ d := by
  have even : Even (gap b l m) := (even_labels empty l).sub (even_labels empty m)
  exact fun eq => Int.not_odd_iff_even.mpr even (eq.symm ▸ hd)

theorem odd_pair [DecidableEq J] (h : oddSites a = {i, j}) : Odd (a i) ∧ Odd (a j) := by
  have mem (k) (hk : k ∈ oddSites a) := (mem_filter.mp hk).2
  exact ⟨mem _ (by simp [h]), mem _ (by simp [h])⟩

namespace Slots

variable (A : Slots p J G)

omit [Fintype J] [Group G] in
theorem disjoint_slots (ne : i ≠ j) :
    Disjoint (A.sites (some i)) (A.sites (some j)) := by
  exact disjoint_left.mpr fun _ x y => ne (Option.some.inj
    ((A.mem_sites.mp x).symm.trans (A.mem_sites.mp y)))

omit [Group G] in
theorem odd_union [DecidableEq J] (h : oddSites a = {i, j}) :
    A.sites (some i) ∪ A.sites (some j) = oddSites (A.lift a) := by
  have member (k) : Odd (a k) ↔ k = i ∨ k = j := by
    have eq : k ∈ oddSites a ↔ k ∈ ({i, j} : Finset J) := by rw [h]
    simpa [oddSites] using eq
  ext x
  rw [mem_union, mem_sites, mem_sites, oddSites, mem_filter]
  cases e : A.slot x <;> simp [lift, e, member]

omit [Fintype J] [Group G] in
theorem full_card (hp : 0 < p) (i : J) : (A.sites (some i)).card = p := by
  simpa using A.card_sites hp (some i)

omit [Fintype J] in
theorem population_place [Fintype (Phase p)] (π : G →* H) (i : J) (y : H) :
    population π (A.sites (some i)) y =
      ∑ z : Phase p, if π (A.place i z) = y then 1 else 0 := by
  rw [population, card_filter]
  symm
  apply sum_bij (fun z _ => A.place i z)
  · exact fun z _ => A.mem_sites.mpr (A.slot_place i z)
  · intro z _ w _ h
    exact Subtype.ext ((A.letter_place i z).symm.trans
      ((congrArg A.letter h).trans (A.letter_place i w)))
  · exact fun x hx => ⟨(A.coord (some x)).2, mem_univ _, A.place_unique (A.mem_sites.mp hx) rfl⟩
  · exact fun _ _ => rfl

end Slots

end ConductorDescent.Interval
