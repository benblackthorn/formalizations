module

public import ConductorDescent.Interval.GramArm

/-!
# A branch gives exactly three arms

Their three first vertices are all its neighbours. No further
component remains, since any nonempty one must attach as well.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

namespace Data

variable {A : Data I} {u : V I} {S T U W : Finset (V I)} {z x y w : V I}

theorem Arm.start (a : A.Arm S z T x) : x ∈ T ∧ A.B z x = -1 :=
  mem_nbr.mp (a.link.symm ▸ mem_singleton_self x)

theorem Arm.outside (a : A.Arm S z T x) (s : A.Simple u S)
    (hy : y ∈ S) (away : y ∉ T) (nz : y ≠ z) {v : V I} (hv : v ∈ T) : A.B y v = 0 := by
  rcases s.edge hy (a.sub hv) (fun e => away (e.symm ▸ hv)) with h | h
  · exact h
  have back : y ∈ A.nbr S v := mem_nbr.mpr ⟨hy, (A.symm _ _).trans h⟩
  exact (away ((mem_insert.mp (a.closed _ hv back)).resolve_left nz)).elim

theorem Arm.different (a : A.Arm S z T x) (b : A.Arm S z U y) (dis : Disjoint T U) :
    x ≠ y := fun eq => disjoint_left.mp dis a.start.1 (eq.symm ▸ b.start.1)

theorem Simple.fork [Nonempty I] (s : A.Simple u S) (hz : z ∈ S)
    (branch : (A.nbr S z).card = 3) :
    ∃ T U W x y w, A.Arm S z T x ∧ A.Arm S z U y ∧ A.Arm S z W w ∧
      Disjoint T U ∧ Disjoint U W ∧ Disjoint W T ∧
      ∀ v ∈ S, v = z ∨ v ∈ T ∨ v ∈ U ∨ v ∈ W := by
  have region : A.Region S z (S.erase z) := by
    refine ⟨erase_subset _ _, notMem_erase _ _, fun x _ => ?_⟩
    rw [insert_erase hz]
    exact A.nbr_subset _ _
  have eq : A.nbr (S.erase z) z = A.nbr S z := by
    refine (A.nbr_mono (erase_subset _ _) _).antisymm fun x hx => ?_
    have nx : x ≠ z := fun e => s.no_loop hz (e ▸ hx)
    exact mem_nbr.mpr ⟨mem_erase.mpr ⟨nx, (mem_nbr.mp hx).1⟩, (mem_nbr.mp hx).2⟩
  have low {L : Finset (V I)} (r : A.Region S z L) (v) (hv : v ∈ L) :
      (A.nbr S v).card ≤ 2 :=
    s.one_branch hz branch (r.sub hv) (fun e => r.out (e.symm ▸ hv))
  have size := (congrArg Finset.card eq).trans branch
  obtain ⟨T, D, x, a, d, td, tdu, sz⟩ := region.split s hz (low region) (by omega)
  obtain ⟨U, E, y, b, e, ue, ueu, sz'⟩ := d.split s hz (low d) (by omega)
  obtain ⟨W, F, w, c, f, _, wfu, sz''⟩ := e.split s hz (low e) (by omega)
  have empty : F = ∅ := by
    by_contra! h
    have hit := card_pos.mpr (f.attach s hz h)
    omega
  rw [empty, union_empty] at wfu
  rw [← wfu] at ueu ue
  rw [← ueu] at tdu td
  obtain ⟨tu, tw⟩ := disjoint_union_right.mp td
  refine ⟨T, U, W, x, y, w, a, b, c, tu, ue, tw.symm, fun v hv => ?_⟩
  by_cases h : v = z
  · exact .inl h
  have mem : v ∈ S.erase z := mem_erase.mpr ⟨h, hv⟩
  rw [← tdu, mem_union, mem_union] at mem
  exact .inr mem

end Data

end ConductorDescent.Interval.Gram
