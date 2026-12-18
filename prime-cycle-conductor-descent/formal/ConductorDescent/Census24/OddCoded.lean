module

public import ConductorDescent.Census24.OddTemplates

/-!
# From a trial to a pair of template rows

Each represented magnitude is counted twice or more on the
index lists. Decoding may permute each of the slot lists, which
leaves the trial equations unchanged.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Template

variable {q : ℕ} {p : List ℕ} {xs ys : Slots q}

/-- Realizability of a template, expressed in canonical residues. -/
@[expose]
def Printed (q : ℕ) (z : Template) : Prop :=
  ∃ xs ys : Slots q, Trial xs ys ∧ xs.map ZMod.val = z.1 ∧ ys.map ZMod.val = z.2

/-- Read both index rows in a specified palette. -/
@[expose]
def readRows (q : ℕ) (p : List ℕ) (t : Template) : Template :=
  (t.1.map (decode q p),t.2.map (decode q p))

private theorem all_twice [Fact q.Prime] (hn : 2 < q) (ht : Trial xs ys)
    (hp : On p xs ys) (hd : p.Nodup) (i : ℕ) (hi : i < p.length) :
    2 ≤ ((row p xs ++ row p ys).map unsigned).count (i+1) := by
  have hr : ((row p xs ++ row p ys).map unsigned).Perm
      (((xs ++ ys).map mag).map (slot p)) := by
    have hh := ((arrange_perm (xs.map (code p))).append
      (arrange_perm (ys.map (code p)))).map unsigned
    simpa only [row, List.map_append, List.map_map, Function.comp_def, unsigned_code]
      using hh
  have hm := (hp _).mp (List.getElem_mem hi)
  have he : slot p p[i] = i+1 := by
    rw [slot, ite_eq_right (mem_support.mp hm).1, hd.idxOf_getElem i hi]
  rw [hr.count_eq, ← he]
  exact (twice hn ht.paired hm).trans List.count_le_count_map

private theorem read_perm [NeZero q] (hp : On p xs ys) :
    ((row p xs).map (decode q p)).Perm (xs.map ZMod.val) := by
  have hh := (arrange_perm (xs.map (code p))).map (decode q p)
  rw [List.map_map] at hh
  exact hh.trans (List.Perm.of_eq (List.map_congr_left fun _ hx => hp.decode hx))

private theorem realize [NeZero q] {l : List ℕ}
    (h : l.Perm (xs.map ZMod.val)) : ∃ zs, xs.Perm zs ∧ zs.map ZMod.val = l := by
  refine ⟨l.map (Nat.cast (R := ZMod q)),?_,?_⟩
  · have hh := h.symm.map (Nat.cast (R := ZMod q))
    simpa [Function.comp_def] using hh
  rw [List.map_map]
  refine Eq.trans (List.map_congr_left fun n hn => ?_) (List.map_id l)
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (h.mem_iff.mp hn)
  exact ZMod.val_natCast_of_lt (ZMod.val_lt x)

theorem template_of_uses [Fact q.Prime] (hq : q.Coprime 5) (hn : 2 < q) (hd : p.Nodup)
    (h : Uses q p) : ∃ t ∈ templates p.length, Printed q (readRows q p t) := by
  obtain ⟨xs,ys,ht,hp,hx,hy,ho⟩ := oriented hq hn h
  obtain ⟨as,ha,he⟩ := realize (read_perm hp)
  obtain ⟨bs,hb,hf⟩ := realize (read_perm hp.swap)
  exact ⟨_,mem_templates (row_mem ht hp hx) (row_mem ht.swap hp.swap hy) ho
    (all_twice hn ht hp hd),as,bs,ht.permute ha hb,he,hf⟩

end ConductorDescent.Census24.OddLabels
