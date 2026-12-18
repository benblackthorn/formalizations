module

public import ConductorDescent.Interval.GramFork

/-!
# Peeling the first vertex of an arm

The first vertex is adjacent to its parent and to at most one
remaining vertex. A nonempty remainder is again an arm, permitting
induction without choosing an ordering of all the vertices.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

namespace Data.Arm

variable {A : Data I} {u : V I} {S T : Finset (V I)} {z x : V I}

theorem neighbors (a : A.Arm S z T x) (s : A.Simple u S) :
    A.nbr S x = insert z (A.nbr (T.erase x) x) := by
  ext y
  constructor
  · intro hy
    rcases mem_insert.mp (a.closed _ a.start.1 hy) with rfl | h
    · exact mem_insert_self _ _
    have ne : y ≠ x := by
      rintro rfl
      exact s.no_loop (a.sub a.start.1) hy
    exact mem_insert_of_mem (mem_nbr.mpr ⟨mem_erase.mpr ⟨ne, h⟩, (mem_nbr.mp hy).2⟩)
  · intro hy
    rcases mem_insert.mp hy with rfl | h
    · exact mem_nbr.mpr ⟨a.parent, (A.symm _ _).trans a.start.2⟩
    exact A.nbr_mono ((erase_subset _ _).trans a.sub) x h

private theorem tail_region (a : A.Arm S z T x) : A.Region S x (T.erase x) := by
  refine ⟨(erase_subset _ _).trans a.sub, notMem_erase _ _, fun y hy w hw => ?_⟩
  rw [insert_erase a.start.1]
  obtain ⟨ne, yt⟩ := mem_erase.mp hy
  rcases mem_insert.mp (a.closed _ yt hw) with he | ht
  · subst w
    have link : y ∈ A.nbr T z := mem_nbr.mpr ⟨yt, (A.symm _ _).trans (mem_nbr.mp hw).2⟩
    rw [a.link] at link
    exact (ne (mem_singleton.mp link)).elim
  exact ht

theorem peel (a : A.Arm S z T x) (s : A.Simple u S) (ne : (T.erase x).Nonempty) :
    ∃ y, A.Arm S x (T.erase x) y := by
  have xs := a.sub a.start.1
  have deg := a.bound x a.start.1
  have out : z ∉ A.nbr (T.erase x) x :=
    fun h => a.out (mem_of_mem_erase (mem_nbr.mp h).1)
  rw [a.neighbors s, card_insert_of_notMem out] at deg
  have tail := a.tail_region
  have pos := card_pos.mpr (tail.attach s xs ne)
  have size : (A.nbr (T.erase x) x).card = 1 := by omega
  have eq : A.nbr (T.erase x) x = A.nbr T x := by
    refine (A.nbr_mono (erase_subset _ _) _).antisymm fun w hw => ?_
    have nw : w ≠ x := by rintro rfl; exact s.no_loop xs hw
    exact mem_nbr.mpr ⟨mem_erase.mpr ⟨nw, (mem_nbr.mp hw).1⟩, (mem_nbr.mp hw).2⟩
  obtain ⟨y, hy⟩ := card_eq_one.mp size
  exact ⟨y, tail, xs, hy,
    s.erase_two a.sub a.two a.start.1 ne (by rw [← eq, size]),
    fun v hv => a.bound v (mem_of_mem_erase hv)⟩

theorem size (a : A.Arm S z T x) : T.card = (T.erase x).card + 1 :=
  (card_erase_add_one a.start.1).symm

end Data.Arm

end ConductorDescent.Interval.Gram
