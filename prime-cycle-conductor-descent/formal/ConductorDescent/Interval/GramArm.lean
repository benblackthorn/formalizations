module

public import ConductorDescent.Interval.GramBranch

/-!
# Removing one arm at a branch

After deleting a vertex, take a connected component of what remains.
It must touch the deleted vertex, and a second attachment is ruled
out by the norm of the sum.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

namespace Data

/-- A union of components obtained by deleting z from S. -/
structure Region (A : Data I) (S : Finset (V I)) (z : V I) (T : Finset (V I)) : Prop where
  sub : T ⊆ S
  out : z ∉ T
  closed : ∀ x ∈ T, A.nbr S x ⊆ insert z T

/-- An arm attached at z, with first vertex x. -/
structure Arm (A : Data I) (S : Finset (V I)) (z : V I)
    (T : Finset (V I)) (x : V I) : Prop extends A.Region S z T where
  parent : z ∈ S
  link : A.nbr T z = {x}
  two : A.B (mass T) (mass T) = 2
  bound : ∀ y ∈ T, (A.nbr S y).card ≤ 2

variable {A : Data I} {u : V I} {S T U : Finset (V I)} {z x y : V I}

theorem Region.attach (h : A.Region S z T) (s : A.Simple u S) (hz : z ∈ S)
    (nt : T.Nonempty) : (A.nbr T z).Nonempty := by
  by_contra! empty
  have dis : Disjoint (S \ T) T := disjoint_left.mpr fun _ hy => (mem_sdiff.mp hy).2
  refine s.connected dis (sdiff_union_of_subset h.sub)
    ⟨z, mem_sdiff.mpr ⟨hz, h.out⟩⟩ nt ?_
  intro w hw v hv
  obtain ⟨ws, wt⟩ := mem_sdiff.mp hw
  rcases s.edge ws (h.sub hv) (fun e => wt (e.symm ▸ hv)) with zero | edge
  · exact zero
  have back : w ∈ A.nbr S v := mem_nbr.mpr ⟨ws, (A.symm _ _).trans edge⟩
  have wz := (mem_insert.mp (h.closed v hv back)).resolve_right wt
  subst w
  have mem : v ∈ A.nbr T z := mem_nbr.mpr ⟨hv, edge⟩
  rw [empty] at mem
  exact (notMem_empty _ mem).elim

theorem Region.part (h : A.Region S z U) (sub : T ⊆ U)
    (closed : ∀ x ∈ U, x ∉ T → ∀ y ∈ T, A.B x y = 0) :
    A.Region S z T ∧ A.Region S z (U \ T) := by
  have back (x) (hx : x ∈ U) (y) (hy : y ∈ A.nbr S x) (nz : y ≠ z) : y ∈ U :=
    (mem_insert.mp (h.closed _ hx hy)).resolve_left nz
  constructor
  · refine ⟨sub.trans h.sub, fun hz => h.out (sub hz), fun x hx y hy => ?_⟩
    apply mem_insert.mpr
    by_cases eq : y = z
    · exact .inl eq
    refine .inr (Classical.byContradiction fun out => ?_)
    have edge := (A.symm y x).trans (mem_nbr.mp hy).2
    have zero := closed y (back _ (sub hx) _ hy eq) out x hx
    omega
  refine ⟨sdiff_subset.trans h.sub, fun hz => h.out (mem_sdiff.mp hz).1, fun x hx y hy => ?_⟩
  apply mem_insert.mpr
  by_cases eq : y = z
  · exact .inl eq
  obtain ⟨xu, xt⟩ := mem_sdiff.mp hx
  refine .inr (mem_sdiff.mpr ⟨back _ xu _ hy eq, fun yt => ?_⟩)
  have zero := closed _ xu xt _ yt
  have edge := (mem_nbr.mp hy).2
  omega

theorem Region.split (h : A.Region S z U) (s : A.Simple u S) (hz : z ∈ S)
    (low : ∀ y ∈ U, (A.nbr S y).card ≤ 2) (pos : 0 < (A.nbr U z).card) :
    ∃ T V x, A.Arm S z T x ∧ A.Region S z V ∧ Disjoint T V ∧
      T ∪ V = U ∧ (A.nbr V z).card + 1 = (A.nbr U z).card := by
  obtain ⟨T, sub, nt, two, closed⟩ := s.component h.sub
    ((card_pos.mp pos).mono (A.nbr_subset _ _))
  obtain ⟨part, rest⟩ := h.part sub closed
  have hit := part.attach s hz nt
  have le := A.pair_bound (s.norm hz) two (s.above hz) (s.mass_positive part.sub nt)
  rw [s.outside hz part.sub part.out] at le
  have count : (A.nbr T z).card = 1 := by have := card_pos.mpr hit; omega
  obtain ⟨x, hx⟩ := card_eq_one.mp count
  have dis : Disjoint T (U \ T) := disjoint_left.mpr fun _ ht hu => (mem_sdiff.mp hu).2 ht
  have union := union_sdiff_of_subset sub
  refine ⟨T, U \ T, x, ⟨part, hz, hx, two, fun y hy => low y (sub hy)⟩, rest, dis, union, ?_⟩
  have eq := A.nbr_union dis z
  rw [union] at eq
  omega

end Data

end ConductorDescent.Interval.Gram
