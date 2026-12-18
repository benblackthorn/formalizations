module

public import ConductorDescent.Interval.NineteenAxis
import ConductorDescent.Interval.PowerImages

/-!
# How much room remains when a seven-cycle crosses the long subgroup

Suppose a seven-cycle meets the long subgroup at a nonidentity label.
This cycle and its inverse each use six exterior labels. A third distinct
seven-cycle would exceed the support.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B}

namespace Major

variable (h : Major H q)
include h

private theorem meet (b : Band H.support 7 T) :
    (T ∩ axis H.support q).card ≤ 1 :=
  b.meet h.axis_band (by decide) h.prime (by have := h.large; omega)

theorem outside (b : Band H.support 7 T) :
    6 ≤ (T \ axis H.support q).card := by
  have := h.meet b
  have := b.2.1
  have := card_sdiff_add_card_inter T (axis H.support q)
  omega

omit h in
theorem separate (u : Band D 7 T) (v : Band D 7 U)
    (diff : T ≠ U) (S : Finset ℂ) : Disjoint (T \ S) (U \ S) := by
  apply disjoint_left.mpr
  intro z hz hy
  exact diff (u.same v (ne_empty_iff_nonempty.mpr
    ⟨z,mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp hy).1⟩⟩))

private theorem two (u : Band H.support 7 T) (v : Band H.support 7 U)
    (diff : T ≠ U) (b : Band H.support 7 S) : S = T ∨ S = U := by
  by_contra! bad
  let R := axis H.support q
  have sub (Z : Finset ℂ) (p : Band H.support 7 Z) :
      Z \ R ⊆ H.support \ R := sdiff_subset_sdiff p.1 (Subset.refl _)
  have cap := card_le_card (union_subset (union_subset (sub T u) (sub U v)) (sub S b))
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨separate u b bad.1.symm R,separate v b bad.2.symm R⟩),
    card_union_of_disjoint (separate u v diff R), card_sdiff_of_subset h.axis_band.1,
    h.axis_band.2.1] at cap
  have := h.outside u
  have := h.outside v
  have := h.outside b
  have := h.large
  have := H.short
  unfold R at cap
  omega

theorem crossing (some : (shared H.support q).Nonempty) :
    12 ≤ (H.support \ axis H.support q).card ∧ (shared H.support q).card ≤ 2 := by
  obtain ⟨z,hz⟩ := some
  obtain ⟨atLong,T,short,here⟩ := mem_filter.mp hz
  obtain ⟨ne,_,eq⟩ := in_ordinary.mp atLong
  have rev := H.inverse_band short
  have diff : T ≠ opposite T := by
    intro same
    rw [H.symmetric_axis short (by decide) same] at here
    exact ne (coprime_roots ((Nat.coprime_primes (by decide : Nat.Prime 7)
      h.prime).mpr (by have := h.large; omega)) (mem_filter.mp here).2 eq)
  constructor
  · have left := sdiff_subset_sdiff short.1 (Subset.refl (axis H.support q))
    have right := sdiff_subset_sdiff rev.1 (Subset.refl (axis H.support q))
    have := card_le_card (union_subset left right)
    rw [card_union_of_disjoint (separate short rev diff _)] at this
    have := h.outside short
    have := h.outside rev
    omega
  have sub : shared H.support q ⊆
      T ∩ axis H.support q ∪ opposite T ∩ axis H.support q := by
    intro x hx
    obtain ⟨l,S,b,a⟩ := mem_filter.mp hx
    have m := (mem_erase.mp l).2
    rcases h.two short rev diff b with rfl | rfl
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨a,m⟩))
    exact mem_union.mpr (.inr (mem_inter.mpr ⟨a,m⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (h.meet short) (h.meet rev)))

end Major

end ConductorDescent.Interval.Nineteen
