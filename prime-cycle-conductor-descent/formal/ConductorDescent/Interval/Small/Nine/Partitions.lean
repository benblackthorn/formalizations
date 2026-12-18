module

public import ConductorDescent.Interval.Small.Nine.Masks
import Mathlib.Data.List.Nodup

/-!
# Enumerating partitions of the nine occurrences
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

theorem select_perm {l x y : List ℕ} (h : l.Perm (x ++ y)) :
    ∃ a b, (a,b) ∈ selections x.length l ∧ a.Perm x ∧ b.Perm y := by
  induction l generalizing x y with
  | nil =>
    have e := h.length_eq
    cases x <;> cases y <;> simp_all [selections]
  | cons i l ih =>
    cases x with
    | nil => exact ⟨[], i::l, by simp [selections], .refl _, h⟩
    | cons j x =>
      have hit : i ∈ (j :: x) ++ y := h.mem_iff.mp (by simp)
      rcases List.mem_append.mp hit with left | right
      · have p := List.perm_cons_erase left
        obtain ⟨a,b,u,v,w⟩ := ih (h.trans (p.append_right y)).cons_inv
        rw [p.length_eq, List.length_cons, selections]
        exact ⟨i::a, b, List.mem_append_left _ (List.mem_map.mpr ⟨(a,b),u,rfl⟩),
          (v.cons i).trans p.symm, w⟩
      have p := List.perm_cons_erase right
      obtain ⟨a,b,u,v,w⟩ := ih ((h.trans (p.append_left (j::x))).trans List.perm_middle).cons_inv
      rw [List.length_cons, selections]
      exact ⟨a, i::b, List.mem_append_right _ (List.mem_map.mpr ⟨(a,b),u,rfl⟩),
        v, (w.cons i).trans p.symm⟩

/-- Occurrence numbers in fibre i in order of increasing high coordinate. -/
@[expose]
def layer (e : Fin 3 × Fin 3 ≃ Fin 9) (i : Fin 3) :=
  [(e (i,0)).val,(e (i,1)).val,(e (i,2)).val]

private theorem grid_perm (e : Fin 3 × Fin 3 ≃ Fin 9) :
    List.Perm [0,1,2,3,4,5,6,7,8] (layer e 0 ++ (layer e 1 ++ layer e 2)) := by
  let sites : List (Fin 3 × Fin 3) :=
    [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
  let ns : List (Fin 9) := [0,1,2,3,4,5,6,7,8]
  have h : ns.Perm (sites.map e) := by
    apply (List.perm_ext_iff_of_nodup (by decide) (List.Nodup.map e.injective
      (by decide))).2
    intro j
    have a : j ∈ ns := (by decide : ∀ i, i ∈ ns) j
    have b : e.symm j ∈ sites :=
      (by decide : ∀ i k : Fin 3, (i,k) ∈ sites) (e.symm j).1 (e.symm j).2
    exact ⟨fun _ => List.mem_map.mpr ⟨_,b,e.apply_symm_apply j⟩, fun _ => a⟩
  exact h.map Fin.val

theorem partition (e : Fin 3 × Fin 3 ≃ Fin 9) (z : e (0,0) = 0) :
    ∃ a b c, (a,b,c) ∈ trios ∧ a.Perm (layer e 0) ∧
      b.Perm (layer e 1) ∧ c.Perm (layer e 2) := by
  let x := [(e (0,1)).val,(e (0,2)).val]
  have h : layer e 0 = 0::x := by rw [layer,z]; rfl
  have p := grid_perm e
  rw [h, List.cons_append] at p
  obtain ⟨a,r,u,v,w⟩ := select_perm p.cons_inv
  obtain ⟨b,c,d,f,g⟩ := select_perm w
  refine ⟨0::a,b,c,List.mem_flatMap.mpr ⟨(a,r),u,List.mem_map.mpr ⟨(b,c),d,rfl⟩⟩,?_,f,g⟩
  rw [h]
  exact v.cons _

end ConductorDescent.Interval.Small.NineSites
